package lists.backend

import lists.ast.*
import lists.diag.*
import lists.eval.{EvSt, Interp, ProgramLoader, Values}
import lists.module.ModuleLoader
import lists.typeck.{Checker, ModuleCache}

/** コンパイル対象のソース。`name` は source map の `sources` に載る名前。 */
final case class SourceFile(path: String, name: String)

final case class OutFile(name: String, content: String)

/** コンパイル成果物（ファイル群は呼び出し側が書き出す。core は I/O を持たない）。 */
final case class CompileResult(files: Vector[OutFile], diagnostics: Vector[Diagnostic], entry: String)

final case class RunOutput(stdout: String, stderr: String, code: Int)

/** バックエンド実行時の外部プロセス実行（CLI/テストが実装して注入する）。 */
trait ProcessRunner:
  def runNode(dir: String, entry: String): Either[String, RunOutput]

/** バックエンドの規約（§12）。新バックエンドは compile/execute を実装して registry に登録する。 */
trait Backend:
  def name: String
  def compile(sources: Vector[SourceFile], loader: ModuleLoader, seed: Long): CompileResult
  def execute(result: CompileResult, sources: Vector[SourceFile], loader: ModuleLoader, runner: ProcessRunner): Either[String, RunOutput]

/** 1 ソース分のフロントエンド結果。 */
final case class Frontend(file: String, defs: Vector[CoreDef], typeNames: Set[String], aliases: Types.AliasEnv)

object Frontends:
  /** lex → parse → desugar → check をソースごとに回し、診断を集める（診断の重複を含む）。 */
  def run(sources: Vector[SourceFile], loader: ModuleLoader): (Vector[Diagnostic], Vector[Frontend], Set[String]) =
    val zero = (Vector.empty[Diagnostic], Vector.empty[Frontend], ModuleCache.empty)
    val (diags, fes, cache) = sources.foldLeft(zero) { case ((ds, fs, cache), sf) =>
      loader.read(sf.path) match
        case None =>
          val d = Diagnostic.error(DiagKind.ImportNotFound, Span(sf.path, 0, 0, 1, 1), s"ファイルを読めません: '${sf.path}'")
          (ds :+ d, fs, cache)
        case Some(src) =>
          val lex = lists.lexer.Lexer.tokenize(src, sf.path)
          val (program, _) = lists.parser.Parser.parseProgram(lex)
          val dsr = lists.desugar.Desugar.desugar(program)
          // 字句・構文・脱糖の診断は checkFile の結果にすでに含まれる（二重に足さない、§9）
          val (checked, cache2) = Checker.checkFile(sf.path, cache, loader)
          val fe = Frontend(sf.path, dsr.defs, checked.typeAliases.keySet.toSet, checked.typeAliases)
          (ds ++ checked.diagnostics, fs :+ fe, cache2)
    }
    val impure = cache.modules.values.flatMap(_.defnPurity.collect { case (n, false) => n }).toSet
    (diags, fes, impure)

object Closure:
  /** entry とその import 先を依存先が先になる順で列挙する（差分テスト/実行用）。 */
  def sources(entry: String, loader: ModuleLoader): Vector[String] =
    def go(path: String, seen: Vector[String]): Vector[String] =
      if seen.contains(path) then seen
      else
        loader.read(path) match
          case None => seen :+ path
          case Some(src) =>
            val (program, _) = lists.parser.Parser.parseProgram(lists.lexer.Lexer.tokenize(src, path))
            val imports = lists.desugar.Desugar.desugar(program).defs.collect { case i: CoreDef.Import => i.path }
            val targets = imports.flatMap(ip => lists.module.ModulePaths.resolveImportPath(path, ip, loader.cwd))
            targets.foldLeft(seen :+ "")((acc, t) => go(t, acc.filterNot(_.isEmpty))).filterNot(_.isEmpty) :+ path
    go(entry, Vector.empty)

object Resources:
  private def text(name: String): String =
    scala.util.Try {
      val in = getClass.getResourceAsStream("/lists/backend/" + name)
      scala.util.Using.resource(in)(s => new String(s.readAllBytes(), java.nio.charset.StandardCharsets.UTF_8))
    }.getOrElse("")
  lazy val runtimeJs: String = text("runtime.js")
  lazy val propRuntimeJs: String = text("prop_runtime.js")

object JsBackend extends Backend:
  val name: String = "js"

  private def outName(source: String): String = source.replace(".ume", ".js")

  def compile(sources: Vector[SourceFile], loader: ModuleLoader, seed: Long): CompileResult =
    val (diags0, fes, impure) = Frontends.run(sources, loader)
    val results = sources.zip(fes).map { case (sf, fe) =>
      val out = outName(sf.name)
      JsEmit.emit(EmitInput(fe.defs, out, sf.name, fe.typeNames, impure, seed, fe.aliases)) match
        case Left(errs) => (out, Left(errs))
        case Right(o)   => (out, Right(o))
    }
    val diags = Diagnostics.normalize(results.foldLeft(diags0) { case (ds, (_, r)) => r.fold(ds ++ _, _ => ds) })
    val files = results.flatMap { case (out, r) =>
      r.fold(_ => Vector.empty, o =>
        Vector(OutFile(out, o.js), OutFile(out + ".map", o.map)) ++
          (if o.usesProp then Vector(OutFile("prop-runtime.js", Resources.propRuntimeJs)) else Vector.empty))
    }
    val entries = results.collect { case (out, Right(_)) => out }
    CompileResult(files :+ OutFile("runtime.js", Resources.runtimeJs), diags, entries.lastOption.getOrElse(""))

  def execute(result: CompileResult, sources: Vector[SourceFile], loader: ModuleLoader, runner: ProcessRunner): Either[String, RunOutput] =
    runner.runNode("", result.entry)

/** モックバックエンド: コンパイルはフロントエンドのみ、実行はインタープリタで example を評価する。 */
object MockBackend extends Backend:
  val name: String = "mock"

  def compile(sources: Vector[SourceFile], loader: ModuleLoader, seed: Long): CompileResult =
    val (diags, _, _) = Frontends.run(sources, loader)
    CompileResult(Vector.empty, Diagnostics.normalize(diags), "mock")

  def execute(result: CompileResult, sources: Vector[SourceFile], loader: ModuleLoader, runner: ProcessRunner): Either[String, RunOutput] =
    val start: Either[String, (Vector[CoreDef], Interp.Globals, Set[String])] = Right((Vector.empty, Interp.stdlibGlobals, Set.empty))
    val loaded = sources.foldLeft(start) {
      case (Left(e), _) => Left(e)
      case (Right((_, g, seen)), sf) =>
        ProgramLoader.loadFile(sf.path, loader, g, seen).left.map(_.message).map(l => (l.defs, l.globals, l.seen))
    }
    loaded.flatMap { case (own, g, _) =>
      Interp.runExamples(own, g, EvSt.empty)._1.left.map(_.message).map { rs =>
        val out = rs.map { r =>
          val tag = if r.pass then "ok" else "FAIL"
          s"example ${r.index}: $tag ${ujson.write(Values.toJson(r.actual))}\n"
        }.mkString
        RunOutput(out, "", 0)
      }
    }

object Backends:
  val registry: Vector[Backend] = Vector(JsBackend, MockBackend)
  val names: Vector[String] = registry.map(_.name)
  def lookup(name: String): Option[Backend] = registry.find(_.name == name)
