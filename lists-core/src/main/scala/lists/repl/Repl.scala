package lists.repl

import lists.ast.*
import lists.desugar.Desugar
import lists.diag.*
import lists.eval.*
import lists.lexer.Lexer
import lists.module.ModuleLoader
import lists.parser.Parser
import lists.typeck.{Checker, ModuleCache}
import lists.util.Rng

import scala.collection.immutable.TreeMap

/** REPL（JSON Lines、§10.1）。状態は不変値で、各リクエストが新しい状態を返す。 */
final case class Repl(
    defs: Vector[CoreDef],
    contextFile: String,
    globals: Interp.Globals,
    cache: ModuleCache,
    hostMode: Host.Mode,
    mockActive: Boolean,
    hostLog: Vector[HostCall],
    seed: Long,
    aliases: Types.AliasEnv,
    loader: ModuleLoader
):
  import JsonOut.*

  private def errorsJson(ds: Vector[Diagnostic]): String = arr(ds.map(d => sorted(DiagJson.diagnostic(d))))
  private def fail(id: String, ds: Vector[Diagnostic]): String = obj("id" -> id, "ok" -> "false", "errors" -> errorsJson(ds))
  private def failMsg(id: String, kind: String, message: String): String =
    obj("id" -> id, "ok" -> "false", "errors" -> arr(Vector(obj("kind" -> str(kind), "message" -> str(message)))))

  /** 読み込んだ effect 宣言から host を再構築して注入する（mock モードのみ）。 */
  private def refreshHost(effects: TreeMap[String, Type], als: Types.AliasEnv, cache0: ModuleCache): (Interp.Globals, ModuleCache, Boolean) =
    if hostMode != Host.Mode.Mock then (globals, cache0, mockActive)
    else
      val c = cache0.copy(hostBindings = cache0.hostBindings.updated("host", Host.hostType(effects)))
      (globals.updated("host", Host.mockObj(effects, als)), c, true)

  /** 1 行を処理する。None は quit（終了）。 */
  def handleLine(line: String): (Option[String], Repl) =
    scala.util.Try(ujson.read(line)).toOption match
      case None =>
        (Some(obj("ok" -> "false", "errors" -> arr(Vector(obj("kind" -> str("parse-error"), "message" -> str("invalid JSON line")))))), this)
      case Some(req) =>
        val idV: ujson.Value = req.objOpt.flatMap(_.get("id")).getOrElse(ujson.Null)
        val id = ujson.write(idV)
        def field(k:
 String): Option[ujson.Value] = req.objOpt.flatMap(_.get(k))
        def strField(k: String): String = field(k).flatMap(_.strOpt).getOrElse("")
        field("op").flatMap(_.strOpt) match
          case Some("quit")     => (None, this)
          case Some("eval")     => val (r, s) = evalOp(id, strField("src")); (Some(r), s)
          case Some("test")     => val (r, s) = testOp(id); (Some(r), s)
          case Some("prop")     =>
            val seedOpt = field("seed").flatMap(_.numOpt).map(_.toLong)
            val (r, s) = propOp(id, strField("name"), seedOpt); (Some(r), s)
          case Some("reload")   => val (r, s) = reloadOp(id, strField("file")); (Some(r), s)
          case Some("host-log") => (Some(hostLogOp(id)), this)
          case Some("type-of")  => val (r, s) = typeOfOp(id, strField("src")); (Some(r), s)
          case other =>
            (Some(failMsg(id, "parse-error", s"unknown op: ${other.getOrElse("")}")), this)

  private def evalOp(id: String, src: String): (String, Repl) =
    val (program, parseDiags) = Parser.parseProgram(Lexer.tokenize(src, "repl.ume"))
    if parseDiags.nonEmpty then (fail(id, parseDiags), this)
    else
      val ds = Desugar.desugar(program)
      if ds.diagnostics.nonEmpty then (fail(id, ds.diagnostics), this)
      else
        val all = defs ++ ds.defs
        val (result, st) = Checker.createContext(all, contextFile, cache, loader)
        if result.diagnostics.nonEmpty then (fail(id, result.diagnostics), copy(cache = st.cache))
        else
          val (g1, c1, mock1) = refreshHost(result.effects, result.typeAliases, st.cache)
          val next = copy(cache = c1, globals = Interp.loadDefs(ds.defs, g1), mockActive = mock1, aliases = result.typeAliases, defs = all)
          ds.defs.reverseIterator.collectFirst { case d: CoreDef.Defn => d.name } match
            case Some(name) =>
              val tstr = result.valueTypes.get(name) match
                case Some(t) => Types.printType(Types.normalizeType(t, resu
lt.typeAliases), result.typeAliases)
                case None    => "?"
              (obj("id" -> id, "ok" -> "true", "defined" -> str(name), "type" -> str(tstr)), next)
            case None => (obj("id" -> id, "ok" -> "true"), next)

  private def testOp(id: String): (String, Repl) =
    val g = Interp.loadDefs(defs, globals)
    val (r, st) = Interp.runExamples(defs, g, EvSt.empty.copy(hostLog = hostLog))
    val next = copy(globals = g, hostLog = if mockActive then st.hostLog else hostLog)
    r match
      case Right(results) =>
        if results.forall(_.pass) then
          (obj("id" -> id, "ok" -> "true", "results" -> arr(results.map(x =>
            obj("example" -> str(s"example ${x.index}"), "pass" -> x.pass.toString)))), next)
        else
          (obj("id" -> id, "ok" -> "false", "failures" -> arr(results.filterNot(_.pass).map(x =>
            obj("example" -> str(s"example ${x.index}"), "actual" -> str(Values.print(x.actual)),
              "expected" -> str(Values.print(x.expected)))))), next)
      case Left(e) => (failMsg(id, "internal-error", e.message), next)

  private def propOp(id: String, name: String, seedOpt: Option[Long]): (String, Repl) =
    val sd = seedOpt.getOrElse(seed)
    defs.collectFirst { case p: CoreDef.Prop if p.name == name => p } match
      case None => (failMsg(id, "unbound-symbol", s"prop が見つかりません: '$name'"), this)
      case Some(p) =>
        val (outcome, st) = PropRun.runProp(p.name, p.params, p.body, globals, aliases, sd, PropRun.DefaultMaxTrials,
          EvSt.empty.copy(hostLog = hostLog))
        (PropRun.resultJson(id, p.name, sd, p.params, p.body, outcome), copy(hostLog = if mockActive then st.hostLog else hostLog))

  private def hostLogOp(id: String): String =
    if mockActive then
      obj("id" -> id, "ok" -> "true", "host" -> str("mock"),
        "calls" -> arr(hostLog.map(c => obj("effect" -> str(c.effect), "args" -> arr(c.args.map(a => str(Values.print(a))))))))
    else obj("id" -> id, "ok" -> "tru
e", "host" -> str(hostMode.name), "calls" -> "[]")

  private def reloadOp(id: String, file: String): (String, Repl) =
    val abs = if file.startsWith("/") || loader.cwd.isEmpty then file else loader.cwd + "/" + file
    val (checked, cache1) = Checker.checkFile(abs, cache, loader)
    if checked.diagnostics.nonEmpty then (fail(id, checked.diagnostics), copy(cache = cache1))
    else
      ProgramLoader.loadFile(abs, loader, globals, Set.empty) match
        case Right(l) =>
          val (g1, c1, mock1) = copy(globals = l.globals).refreshHost(checked.effects, checked.typeAliases, cache1)
          (obj("id" -> id, "ok" -> "true"),
            copy(defs = defs ++ l.defs, globals = g1, cache = c1, mockActive = mock1, contextFile = abs, aliases = checked.typeAliases))
        case Left(e) => (failMsg(id, "internal-error", e.message), copy(cache = cache1))

  private def typeOfOp(id: String, src: String): (String, Repl) =
    val (exprOpt, diags) = Parser.parseExpr(src, "repl.ume")
    if diags.nonEmpty then (fail(id, diags), this)
    else
      exprOpt match
        case None => (failMsg(id, "parse-error", "式としてパースできません"), this)
        case Some(expr) =>
          val core = Desugar.desugarExpr(expr)
          val (result, st) = Checker.createContext(defs, contextFile, cache, loader)
          if result.diagnostics.nonEmpty then (fail(id, result.diagnostics), copy(cache = st.cache))
          else
            val (t, st2) = Checker.inferExpr(core, st)
            (obj("id" -> id, "ok" -> "true",
              "type" -> str(Types.printType(Types.normalizeType(t, result.typeAliases), result.typeAliases))), copy(cache = st2.cache))

object Repl:
  def create(mode: Host.Mode, seed: Long, loader: ModuleLoader): Repl =
    Repl(Vector.empty, "repl.ume", Interp.stdlibGlobals, ModuleCache.empty, mode, false, Vector.empty, seed, Keys.emptyMap, loader)
