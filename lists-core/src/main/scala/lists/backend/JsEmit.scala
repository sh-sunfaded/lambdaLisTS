package lists.backend

import lists.ast.*
import lists.ast.Keys.given
import lists.diag.*
import lists.typeck.Stdlib

import scala.collection.immutable.TreeSet

final case class EmitInput(
    defs: Vector[CoreDef],
    file: String,
    sourceFile: String,
    typeNames: Set[String],
    /** import 先も含む defn! 名（async 判定用）。 */
    impureNames: Set[String],
    seed: Long,
    aliases: Types.AliasEnv
)

final case class EmitOutput(js: String, map: String, usesProp: Boolean)

object JsEmit:
  import G.*
  import JsNames.*

  private val ObjIndent = ""

  /** 本体の生成環境（静的情報）。 */
  private final class Env(input: EmitInput):
    val userNames: Set[String] = input.defs.collect { case d: CoreDef.Defn => d.name }.toSet
    val exportNames: Set[String] = input.defs.collect { case e: CoreDef.Export => e.names }.flatten.toSet
    val analysis: Tail.Analysis = Tail.analyze(input.defs)
    val impure: Set[String] = input.impureNames ++ input.defs.collect { case d: CoreDef.Defn if !d.pure => d.name }
    val usesAsync: Boolean = input.defs.exists {
      case d: CoreDef.Defn => !d.pure || Cores.hasEffectCall(d.body) || Cores.callsImpure(d.body, impure)
      case e: CoreDef.Example => Cores.hasEffectCall(e.actual) || Cores.hasEffectCall(e.expected)
      case p: CoreDef.Prop => Cores.hasEffectCall(p.body)
      case _ => false
    }
    val hasProps: Boolean = input.defs.exists { case _: CoreDef.Prop => true; case _ => false }
    val decimalUsed: Boolean = input.defs.exists {
      case d: CoreDef.Defn =>
        Cores.usesDecimal(d.body) || d.params.exists(_.ty == Type.Dec) || d.ret == Type.Dec
      case e: CoreDef.Example => Cores.usesDecimal(e.actual) || Cores.usesDecimal(e.expected)
      case p: CoreDef.Prop => Cores.usesDecimal(p.body) || p.params.exists(_.ty == Type.Dec)
      case _ => false
    }
    val usesTrampoline: Boolean = analysis.kinds.values.exists(_ == TailKind.Trampoline)
    def runtimeRef(name: String): String = if userNames.contains(name) then jsName(name) else name

  // ---------- 式・文 ----------

  private def varRef(env: Env, name: String): G[String] =
    if env.userNames.contains(name) then pure(jsName(name))
    else if RuntimeExports.contains(name) then pure(env.runtimeRef(name))
    else if Stdlib.schemes.contains(name) then use(name).map(_ => stdlibJsName(name))
    else pure(jsName(name))

  private def lamAsync(env: Env, body: Core): Boolean = Cores.hasEffectCall(body) || Cores.callsImpure(body, env.impure)

  private def armCond(p: CPat, s: String): String = p match
    case _: CPat.Wildcard | _: CPat.Var => "true"
    case CPat.Lit(v, _)                 => s"$s === ${litJs(v)}"
    case CPat.Or(ps, _)                 => ps.map(sub => "(" + armCond(sub, s) + ")").mkString(" || ")
    case CPat.Obj(fields, _) =>
      val head = s"""typeof $s === "object" && $s !== null && !Array.isArray($s)"""
      (head +: fields.map { case (n, sub) => "(" + armCond(sub, s + "." + jsName(n)) + ")" }).mkString(" && ")
    case CPat.Arr(els, _) =>
      val head = Vector(s"Array.isArray($s)", s"$s.length === ${els.length}")
      (head ++ els.zipWithIndex.map { case (el, i) => "(" + armCond(el, s"$s[$i]") + ")" }).mkString(" && ")

  private def armBinds(p: CPat, s: String, ind: String): Vector[String] = p match
    case CPat.Var(name, _) => Vector(s"${ind}const ${jsName(name)} = $s;")
    case CPat.Obj(fields, _) => fields.flatMap { case (n, sub) => armBinds(sub, s + "." + jsName(n), ind) }
    case CPat.Arr(els, _) => els.zipWithIndex.flatMap { case (el, i) => armBinds(el, s"$s[$i]", ind) }
    case _ => Vector.empty

  private def stmt(env: Env, e: Core, ind: String, cx: Cx): G[Unit] =
    seq(mark(e.span, None), stmtBody(env, e, ind, cx))

  private def stmtBody(env: Env, e: Core, ind: String, cx: Cx): G[Unit] =
    val tailHandled: Option[G[Unit]] = (cx.tail, e) match
      case (Some(TailCtx.SelfLoop(fnJs, params)), Core.App(Core.Var(name, _), args, _)) if jsName(name) == fnJs =>
        Some(
          for
            ids <- seqFresh(args.length)
            temps = ids.map(i => s"$$a$i")
            _ <- seqAll(temps.zip(args).map { case (t, a) =>
              seq(w(s"${ind}const $t = "), expr(env, a, ind, cx), w(";\n"))
            })
            _ <- seqAll(params.zip(temps).map { case (p, t) => line(s"$ind$p = $t;") })
            _ <- line(s"${ind}continue;")
          yield ())
      case (Some(TailCtx.Trampoline(members)), Core.App(f, args, _)) =>
        val callee: G[Unit] = f match
          case Core.Var(name, _) if members.contains(name) => w(jsName(name) + "$inner")
          case _                                           => expr(env, f, ind, cx)
        Some(
          seq(
            w(s"${ind}return $$thunk("),
            callee,
            w(", ["),
            sepBy(args.map(a => expr(env, a, ind, cx)), ", "),
            w("]);\n")))
      case _ => None
    tailHandled.getOrElse(e match
      case _: Core.Do => doStmt(env, e, ind, cx)
      case Core.If(c, t, f, _) =>
        seq(
          w(s"${ind}if ("), expr(env, c, ind, cx), w(") {\n"),
          stmt(env, t, ind + "  ", cx),
          w(s"\n$ind} else {\n"),
          stmt(env, f, ind + "  ", cx),
          w(s"\n$ind}\n"))
      case Core.Let(name, rhs, body, _) =>
        seq(w(s"${ind}const ${jsName(name)} = "), expr(env, rhs, ind, cx), w(";\n"), stmt(env, body, ind, cx))
      case _: Core.Match => matchTail(env, e, ind, cx, None)
      case _             => seq(w(s"${ind}return "), expr(env, e, ind, cx), w(";\n")))

  private def seqFresh(n: Int): G[Vector[Int]] =
    (0 until n).foldLeft(pure(Vector.empty[Int])) { (acc, _) => acc.flatMap(v => fresh.map(i => v :+ i)) }

  private def doStmt(env: Env, e: Core, ind: String, cx: Cx): G[Unit] = e match
    case Core.Do(binds, body, _) =>
      val bindGs = binds.map { b =>
        for
          n <- fresh
          r = s"$$r$n"
          isEffect = b.expr match { case _: Core.EffectCall => true; case _ => false }
          _ <- seq(w(s"${ind}const $r = "), expr(env, b.expr, ind, cx), w(";\n"))
          _ <-
            if isEffect then
              seq(
                line(s"""${ind}if ($r !== null && $r.tag === "Err") return $r;"""),
                if b.name != "_" then
                  line(s"""${ind}const ${jsName(b.name)} = ($r !== null && $r.tag === "Ok") ? $r.value : $r;""")
                else unit)
            else
              seq(
                line(s"""${ind}if ($r.tag === "Err") return $r;"""),
                if b.name != "_" then line(s"${ind}const ${jsName(b.name)} = $r.value;") else unit)
        yield ()
      }
      seq(seqAll(bindGs), stmt(env, body, ind, cx))
    case _ => unit

  private def matchTail(env: Env, e: Core, ind: String, cx: Cx, bound: Option[String]): G[Unit] = e match
    case Core.Match(scrutinee, arms, _) =>
      val sG: G[String] = bound match
        case Some(b) => pure(b)
        case None =>
          for
            n <- fresh
            s = s"$$s$n"
            _ <- seq(w(s"${ind}const $s = "), expr(env, scrutinee, ind, cx), w(";\n"))
          yield s
      sG.flatMap { s =>
        val upto = arms.indexWhere(a => armCond(a.pattern, s) == "true") match
          case -1 => arms
          case i  => arms.take(i + 1)
        val hasCatchAll = upto.length < arms.length || upto.exists(a => armCond(a.pattern, s) == "true")
        val armGs = upto.zipWithIndex.map { case (arm, i) =>
          val cond = armCond(arm.pattern, s)
          val head =
            if cond == "true" then w(ind + (if i == 0 then "{\n" else "else {\n"))
            else w(ind + (if i == 0 then "if" else "else if") + s" ($cond) {\n")
          seq(
            head,
            seqAll(armBinds(arm.pattern, s, ind + "  ").map(line)),
            stmt(env, arm.body, ind + "  ", cx),
            w(s"\n$ind}\n"))
        }
        seq(
          seqAll(armGs),
          if !hasCatchAll then w(s"""${ind}else {\n$ind  throw new Error("non-exhaustive match");\n$ind}\n""") else unit)
      }
    case _ => unit

  private def expr(env: Env, e: Core, ind: String, cx: Cx): G[Unit] =
    val isCall = e match { case _: Core.App | _: Core.EffectCall => true; case _ => false }
    if cx.inAsync && isCall then seq(w("(await "), exprInner(env, e, ind, cx), w(")"))
    else exprInner(env, e, ind, cx)

  private def exprInner(env: Env, e: Core, ind: String, cx: Cx): G[Unit] =
    val noTail = cx.copy(tail = None)
    seq(mark(e.span, None), e match
      case Core.Lit(v, _) => w(litJs(v))
      case Core.Var(name, _) => varRef(env, name).flatMap(w)
      case Core.Lam(params, _, body, _, _) =>
        val pjs = params.map(p => jsName(p.name)).mkString(", ")
        val la = lamAsync(env, body)
        seq(
          w(s"(${if la then "async " else ""}($pjs) => {\n"),
          stmt(env, body, ind + "  ", cx.copy(inAsync = la, tail = None)),
          w(s"$ind})"))
      case Core.App(f, args, _) =>
        val special: Option[G[Unit]] = f match
          case Core.Var(n, _) if !env.userNames.contains(n) && args.length == 2 =>
            n match
              case "bind" =>
                Some(seq(
                  w("""(($b) => $b.tag === "Ok" ? ("""), expr(env, args(1), ind, cx),
                  w(")($b.value) : $b)("), expr(env, args(0), ind, cx), w(")")))
              case "map-result" =>
                val ok = env.runtimeRef("ok")
                Some(seq(
                  w(s"""(($$b) => $$b.tag === "Ok" ? $ok(("""), expr(env, args(1), ind, cx),
                  w(")($b.value)) : $b)("), expr(env, args(0), ind, cx), w(")")))
              case "traverse" =>
                val ok = env.runtimeRef("ok")
                Some(seq(
                  w("(($arr) => { const $out = []; for (const $x of "), expr(env, args(0), ind, cx),
                  w(") { const $r = ("), expr(env, args(1), ind, cx),
                  w(s""")($$x); if ($$r.tag === "Err") return $$r; $$out.push($$r.value); } return $ok($$out); })()""")))
              case _ => None
          case _ => None
        special.getOrElse(
          seq(expr(env, f, ind, cx), w("("), sepBy(args.map(a => expr(env, a, ind, cx)), ", "), w(")")))
      case Core.Let(name, rhs, body, _) =>
        if cx.inAsync then
          seq(w(s"(await (async (${jsName(name)}) => {\n"), stmt(env, body, ind + "  ", noTail),
            w(s"$ind})("), expr(env, rhs, ind, cx), w("))"))
        else
          seq(w(s"((${jsName(name)}) => {\n"), stmt(env, body, ind + "  ", noTail),
            w(s"$ind})("), expr(env, rhs, ind, cx), w(")"))
      case Core.If(c, t, f, _) =>
        seq(w("("), expr(env, c, ind, cx), w(" ? "), expr(env, t, ind, cx), w(" : "), expr(env, f, ind, cx), w(")"))
      case m @ Core.Match(scrutinee, _, _) =>
        fresh.flatMap { n =>
          val s = s"$$s$n"
          if cx.inAsync then
            seq(w(s"(await (async ($s) => {\n"), matchTail(env, m, ind + "  ", noTail, Some(s)),
              w(s"$ind})("), expr(env, scrutinee, ind, cx), w("))"))
          else
            seq(w(s"(($s) => {\n"), matchTail(env, m, ind + "  ", noTail, Some(s)),
              w(s"$ind})("), expr(env, scrutinee, ind, cx), w(")"))
        }
      case Core.Obj(fields, _) =>
        seq(w("{ "), sepBy(fields.map { case (n, c) => seq(w(jsName(n) + ": "), expr(env, c, ind, cx)) }, ", "), w(" }"))
      case Core.Field(o, name, _) =>
        seq(w("("), expr(env, o, ind, cx), w(s").${jsName(name)}"))
      case d: Core.Do =>
        if cx.inAsync then seq(w("(await (async () => {\n"), doStmt(env, d, ind + "  ", noTail), w(s"$ind})())"))
        else seq(w("(() => {\n"), doStmt(env, d, ind + "  ", noTail), w(s"$ind})()"))
      case Core.EffectCall(_, effect, args, _) =>
        if cx.inAsync then
          val h = cx.hostStack.headOption.getOrElse("host")
          seq(w(s"$h.${jsName(effect)}("), sepBy(args.map(a => expr(env, a, ind, cx)), ", "), w(")"))
        else
          w(s"(() => { throw new Error(${Types.jsonString(s"エフェクト $effect! は defn! 本体の外では実行できません")}); })()")
      case Core.Error(message, _) =>
        w(s"(() => { throw new Error(${Types.jsonString(message)}); })()"))

  // ---------- トップレベル形式 ----------

  private def formJs(env: Env, input: EmitInput, d: CoreDef): G[Unit] = d match
    case CoreDef.Defn(name, params, _, body, pure, span, _) =>
      val exported = if env.exportNames.contains(name) then "export " else ""
      val js = jsName(name)
      val kind = env.analysis.kinds.getOrElse(name, TailKind.Normal)
      val pnames = params.map(p => jsName(p.name))
      val paramsJs = pnames.mkString(", ")
      val asyncKw = if pure then "" else "async "
      val hostStack0 = Nil: List[String]
      val hostStack =
        if !pure then (params.headOption.map(p => jsName(p.name)).getOrElse("host")) :: hostStack0 else hostStack0
      val base = Cx(!pure, hostStack, None)
      kind match
        // §8.5: 関数の活性化ごとに呼び出し深さを数え、MAX_CALL_DEPTH 超過で internal-error（インタプリタと同じ数え方）
        case TailKind.Normal =>
          seq(
            mark(span, Some(name)),
            line(s"$exported${asyncKw}function $js($paramsJs) {"),
            line("  $enter();"),
            line("  try {"),
            stmt(env, body, "    ", base),
            line("  } finally { $D.n--; }"),
            line("}"))
        case TailKind.SelfLoop =>
          seq(
            mark(span, Some(name)),
            line(s"$exported${asyncKw}function $js($paramsJs) {"),
            line("  $enter();"),
            line("  try {"),
            mark(span, None),
            line("    while (true) {"),
            stmt(env, body, "      ", base.copy(tail = Some(TailCtx.SelfLoop(js, pnames)))),
            line("    }"),
            line("  } finally { $D.n--; }"),
            line("}"))
        case TailKind.Trampoline =>
          val inner = js + "$inner"
          val members = env.analysis.scc.getOrElse(name, Set(name))
          seq(
            mark(span, Some(name)),
            line(s"${asyncKw}function $inner($paramsJs) {"),
            line("  $enter();"),
            line("  try {"),
            stmt(env, body, "    ", base.copy(tail = Some(TailCtx.Trampoline(members)))),
            line("  } finally { $D.n--; }"),
            line("}"),
            mark(span, Some(name)),
            line(s"$exported${asyncKw}function $js($paramsJs) { return $$run($inner($paramsJs)); }"))
    case CoreDef.Import(path, names, span) =>
      val valueNames = names.filterNot(n => input.typeNames.contains(n)).map(jsName)
      if valueNames.isEmpty then unit
      else
        val jsPath = (if path.endsWith(".ume") then path.dropRight(4) else path) + ".js"
        seq(mark(span, None), line(s"import { ${valueNames.mkString(", ")} } from ${Types.jsonString(jsPath)};"))
    case CoreDef.Prop(name, params, body, _, _) =>
      addProp(PropSpec(name, params, body, "")).flatMap { idx =>
        val js = s"$$prop_$idx"
        val paramsJs = params.map(p => jsName(p.name)).mkString(", ")
        val pa = Cores.hasEffectCall(body) || Cores.callsImpure(body, env.impure)
        // js 名を確定させるため spec を差し替える
        G(st => ((), st.copy(props = st.props.updated(idx, PropSpec(name, params, body, js))), Vector.empty)).flatMap { _ =>
          seq(
            line(s"${if pa then "async " else ""}function $js($paramsJs) {"),
            stmt(env, body, "  ", Cx(pa, Nil, None)),
            line("}"))
        }
      }
    case CoreDef.Example(actual, expected, span, _) =>
      nextExample.flatMap { i =>
        val cx = Cx(env.usesAsync, Nil, None)
        val se = env.runtimeRef("structuralEqual")
        val ser = if env.decimalUsed then "$json(actual)" else "JSON.stringify(actual)"
        seq(
          mark(span, None),
          line("{"),
          w("  const actual = "), expr(env, actual, "  ", cx), w(";\n"),
          w("  const expected = "), expr(env, expected, "  ", cx), w(";\n"),
          line(s"""  if (!$se(actual, expected)) throw new Error("example $i failed: " + $ser);"""),
          line(s"""  console.log("example $i: ok " + $ser);"""),
          line("}"))
      }
    case _ => unit

  // ---------- stdlib 実装（spec §11 のみ） ----------

  private def stdlibImpl(env: Env, name: String): String =
    val se = env.runtimeRef("structuralEqual")
    def arith(op: String, dec: String): String =
      if env.decimalUsed then s"""(a, b) => typeof a === "bigint" ? $dec(a, b) : a $op b""" else s"(a, b) => a $op b"
    name match
      case "+"   => arith("+", "$dec_add")
      case "-"   => arith("-", "$dec_sub")
      case "*"   => arith("*", "$dec_mul")
      case "/"   => arith("/", "$dec_div")
      case "<"   => "(a, b) => a < b"
      case ">"   => "(a, b) => a > b"
      case "<="  => "(a, b) => a <= b"
      case ">="  => "(a, b) => a >= b"
      case "="   => s"(a, b) => $se(a, b)"
      case "mod" => "(a, b) => a % b"
      case "abs" => "(a) => Math.abs(a)"
      case "min" => "(a, b) => { if (Number.isNaN(a)) return b; if (Number.isNaN(b)) return a; return a < b ? a : b; }"
      case "max" => "(a, b) => { if (Number.isNaN(a)) return b; if (Number.isNaN(b)) return a; return a > b ? a : b; }"
      case "not" => "(a) => !a"
      case "str" =>
        if env.decimalUsed then """(a) => typeof a === "bigint" ? $print_dec(a) : $print(a)""" else "(a) => $print(a)"
      case "to-dec" => "(a) => $to_dec(a)"
      case "to-num" => "(a) => Number(a) / 1e18"
      case "str-concat" => """(...a) => a.join("")"""
      case "str-slice" =>
        """(s, i, j) => { const c = [...s]; const [a, b] = $slice_bounds(c.length, i, j); return c.slice(a, b).join(""); }"""
      case "len" => "(s) => [...s].length"
      case "contains?" => "(s, t) => s.includes(t)"
      case "split" => """(s, t) => t === "" ? [...s] : s.split(t)"""
      case "array" => "(...a) => a"
      case "nth" => "(arr, i) => (Number.isInteger(i) && i >= 0 && i < arr.length) ? arr[i] : null"
      case "count" => "(arr) => arr.length"
      case "slice" => "(arr, i, j) => { const [a, b] = $slice_bounds(arr.length, i, j); return arr.slice(a, b); }"
      case "push" => "(arr, x) => [...arr, x]"
      case "concat" => "(arr, b) => [...arr, ...b]"
      case "map" => "(arr, f) => arr.map((x) => f(x))"
      case "filter" => "(arr, f) => arr.filter((x) => f(x))"
      case "fold-left" => "(arr, init, f) => arr.reduce((acc, x) => f(acc, x), init)"
      case "find" => "(arr, f) => { for (const x of arr) if (f(x)) return x; return null; }"
      case "any?" => "(arr, f) => arr.some((x) => f(x))"
      case "all?" => "(arr, f) => arr.every((x) => f(x))"
      case other => s"(() => { throw new Error('unsupported stdlib: ' + ${Types.jsonString(other)}); })"

  private def header(env: Env, used: TreeSet[String]): String =
    val sb = new StringBuilder
    val imports = RuntimeExports.filterNot(env.userNames.contains)
    if imports.nonEmpty then
      val _ = sb.append(s"""import { ${imports.mkString(", ")} } from "./runtime.js";\n""")
    if used.contains("slice") || used.contains("str-slice") then
      val _ = sb.append(JsSnippets.SLICE_BOUNDS_JS)
    if env.hasProps then
      val _ = sb.append("import { runProps } from \"./prop-runtime.js\";\n")
    if used.contains("str") then
      val _ = sb.append(JsSnippets.PRINT_JS)
    used.foreach { n =>
      val _ = sb.append(s"const ${stdlibJsName(n)} = ${stdlibImpl(env, n)};\n")
    }
    if env.decimalUsed then
      val _ = sb.append(JsSnippets.DEC_JS)
    if sb.nonEmpty then
      val _ = sb.append("\n")
    sb.toString

  // ---------- JSON（prop 用） ----------

  private def typeJson(t: Type, aliases: Types.AliasEnv): String =
    def q(s: String): String = Types.jsonString(s)
    Types.normalizeType(t, aliases) match
      case Type.Num  => """{"t":"number"}"""
      case Type.Str  => """{"t":"string"}"""
      case Type.Bool => """{"t":"bool"}"""
      case Type.Nil  => """{"t":"nil"}"""
      case Type.Dec  => """{"t":"decimal"}"""
      case Type.Lit(l) => s"""{"t":"lit","v":${q(l)}}"""
      case Type.Arr(el) => s"""{"el":${typeJson(el, aliases)},"t":"array"}"""
      case Type.Union(ms) => s"""{"members":[${ms.map(typeJson(_, aliases)).mkString(",")}],"t":"union"}"""
      case Type.Obj(fs) =>
        s"""{"fields":{${fs.toVector.map { case (k, v) => q(k) + ":" + typeJson(v, aliases) }.mkString(",")}},"t":"obj"}"""
      case Type.Res(ok, er) => s"""{"err":${typeJson(er, aliases)},"ok":${typeJson(ok, aliases)},"t":"result"}"""
      case _ => """{"t":"other"}"""

  private def spanJson(s: Span): String =
    s"""{"file":${Types.jsonString(s.file)},"start":${s.start},"end":${s.end},"line":${s.line},"col":${s.col}}"""

  private def valueJson(v: Value): String = v match
    case Value.Num(n)  => if n.isNaN || n.isInfinity then """{"Num":null}""" else s"""{"Num":${lists.util.NumFmt.shortest(n)}}"""
    case Value.Dec(d)  => s"""{"Dec":${d.toString}n}"""
    case Value.Str(s)  => s"""{"Str":${Types.jsonString(s)}}"""
    case Value.Bool(b) => s"""{"Bool":$b}"""
    case _             => """{"Nil":null}"""

  private def patJson(p: CPat): String =
    def q(s: String): String = Types.jsonString(s)
    val kind = p match
      case _: CPat.Wildcard => "\"Wildcard\""
      case CPat.Var(n, _) => s"""{"Var":${q(n)}}"""
      case CPat.Lit(v, _) => s"""{"Lit":${valueJson(v)}}"""
      case CPat.Obj(fs, _) => s"""{"Obj":[${fs.map { case (n, sub) => "[" + q(n) + "," + patJson(sub) + "]" }.mkString(",")}]}"""
      case CPat.Arr(es, _) => s"""{"Array":[${es.map(patJson).mkString(",")}]}"""
      case CPat.Or(ps, _) => s"""{"Or":[${ps.map(patJson).mkString(",")}]}"""
    s"""{"kind":$kind,"span":${spanJson(p.span)}}"""

  private def coreJson(e: Core): String =
    def q(s: String): String = Types.jsonString(s)
    def sp(c: Core): String = spanJson(c.span)
    e match
      case Core.Lit(v, _) => s"""{"Lit":{"value":${valueJson(v)},"span":${sp(e)}}}"""
      case Core.Var(n, _) => s"""{"Var":{"name":${q(n)},"span":${sp(e)}}}"""
      case Core.Lam(ps, _, b, pure, _) =>
        s"""{"Lam":{"params":[${ps.map(p => s"""{"name":${q(p.name)},"ty":null}""").mkString(",")}],"ret":null,"body":${coreJson(b)},"pure":$pure,"span":${sp(e)}}}"""
      case Core.App(f, as, _) => s"""{"App":{"f":${coreJson(f)},"args":[${as.map(coreJson).mkString(",")}],"span":${sp(e)}}}"""
      case Core.Let(n, r, b, _) => s"""{"Let":{"name":${q(n)},"rhs":${coreJson(r)},"body":${coreJson(b)},"span":${sp(e)}}}"""
      case Core.If(c, t, f, _) => s"""{"If":{"cond":${coreJson(c)},"then":${coreJson(t)},"else_":${coreJson(f)},"span":${sp(e)}}}"""
      case Core.Match(s, arms, _) =>
        s"""{"Match":{"scrutinee":${coreJson(s)},"arms":[${arms.map(a => s"""{"pattern":${patJson(a.pattern)},"body":${coreJson(a.body)}}""").mkString(",")}],"span":${sp(e)}}}"""
      case Core.Obj(fs, _) =>
        s"""{"Obj":{"fields":[${fs.map { case (n, c) => "[" + q(n) + "," + coreJson(c) + "]" }.mkString(",")}],"span":${sp(e)}}}"""
      case Core.Field(o, n, _) => s"""{"Field":{"obj":${coreJson(o)},"name":${q(n)},"span":${sp(e)}}}"""
      case Core.EffectCall(h, ef, as, _) =>
        s"""{"EffectCall":{"host":${q(h)},"effect":${q(ef)},"args":[${as.map(coreJson).mkString(",")}],"span":${sp(e)}}}"""
      case Core.Do(bs, b, _) =>
        s"""{"Do":{"binds":[${bs.map(x => s"""{"name":${q(x.name)},"expr":${coreJson(x.expr)}}""").mkString(",")}],"body":${coreJson(b)},"span":${sp(e)}}}"""
      case Core.Error(m, _) => s"""{"Error":{"message":${q(m)},"span":${sp(e)}}}"""

  // ---------- 本体 ----------

  def emit(input: EmitInput): Either[Vector[Diagnostic], EmitOutput] =
    val errors: Vector[Diagnostic] = input.defs.flatMap {
      case CoreDef.Error(message, span, path) =>
        Vector(Diagnostic(DiagKind.ParseError, Severity.Error, span, message, Some(ujson.Obj("path" -> path)), None))
      case d: CoreDef.Defn if Cores.containsError(d.body) =>
        Vector(Diagnostic(DiagKind.ParseError, Severity.Error, d.span,
          s"フォーム '${d.name}' にパースエラーの回復ノードが含まれます", Some(ujson.Obj("path" -> d.path)), None))
      case _ => Vector.empty
    }
    if errors.nonEmpty then Left(errors)
    else
      val env = new Env(input)
      val forms = input.defs.sortBy(_.span.start)
      val init = GSt(0, TreeSet.empty[String], 0, Vector.empty)
      val hasDefn = input.defs.exists { case _: CoreDef.Defn => true; case _ => false }
      val depthPrelude: G[Unit] =
        if hasDefn then
          seq(
            line(s"""const $$D = (globalThis[Symbol.for("lists.depth")] ??= { n: 0 });"""),
            line(s"""function $$enter() { if (++$$D.n > ${lists.eval.Interp.MaxCallDepth}) { $$D.n--; throw new Error("internal-error: 再帰深さの上限 ${lists.eval.Interp.MaxCallDepth} を超えました（§8.5）"); } }"""))
        else unit
      val prelude: G[Unit] =
        if env.usesTrampoline then
          seq(
            depthPrelude,
            line("""const $TAIL = Symbol("lists.tail");"""),
            line("const $thunk = (f, args) => ({ [$TAIL]: true, f, args });"),
            if env.usesAsync then
              line("""async function $run(v) { while (v !== null && typeof v === "object" && v[$TAIL] === true) { v = await v.f(...v.args); } return v; }""")
            else
              line("""function $run(v) { while (v !== null && typeof v === "object" && v[$TAIL] === true) { v = v.f(...v.args); } return v; }"""),
            line(""))
        else depthPrelude
      val formsG = seqAll(forms.map(formJs(env, input, _)))
      val ((_, st, bodyPieces), prePieces) =
        val (_, _, pre) = prelude.run(init)
        (formsG.run(init.copy()), pre)
      val hdr = header(env, st.used)
      val propTail: String =
        if env.hasProps then
          val specs = st.props.map { p =>
            val paramsJson = p.params.map(pp => s"{ name: ${Types.jsonString(pp.name)}, ty: ${typeJson(pp.ty, input.aliases)} }")
            s"{ name: ${Types.jsonString(p.name)}, params: [${paramsJson.mkString(", ")}], fn: ${p.js}, core: ${coreJson(p.body)} }"
          }
          s"const $$SEED = ${java.lang.Long.toUnsignedString(input.seed)}n;\nconst $$PROPS = [${specs.mkString(", ")}];\nawait runProps($$PROPS, $$SEED, 100);\n"
        else ""
      val pieces: Vector[Piece] =
        (if hdr.nonEmpty then Vector(Piece.Txt(hdr)) else Vector.empty) ++ prePieces ++ bodyPieces ++
          (if propTail.nonEmpty then Vector(Piece.Txt(propTail)) else Vector.empty)
      val (body, map) = SourceMapOut.render(pieces, input.file, input.sourceFile)
      Right(EmitOutput(body + "\n//# sourceMappingURL=" + input.file + ".map\n", map, env.hasProps))
