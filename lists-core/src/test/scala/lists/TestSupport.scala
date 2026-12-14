package lists

import lists.ast.*
import lists.diag.*
import lists.module.ModuleLoader

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Paths}

/** テスト共通: フィクスチャ読み込み、ディスクローダ、Rust serde 互換の Core IR JSON。 */
object TS:
  def fixturePath(name: String): String = "tests/fixtures/" + name
  def read(path: String): String = new String(Files.readAllBytes(Paths.get(path)), StandardCharsets.UTF_8)
  def fixture(name: String): String = read(fixturePath(name))
  def golden(name: String): ujson.Value = ujson.read(read("tests/golden/" + name))

  /** 実ディスクのローダ（cwd = リポジトリルート）。 */
  object Disk extends ModuleLoader:
    def cwd: String = Paths.get("").toAbsolutePath.toString
    def exists(path: String): Boolean = Files.exists(Paths.get(path))
    def read(path: String): Option[String] = scala.util.Try(TS.read(path)).toOption

  def diagJson(ds: Iterable[Diagnostic]): ujson.Value = DiagJson.diagnostics(ds)

  // ---- Rust serde_json 互換の IR 直列化（golden 比較用） ----
  object Serde:
    def span(s: Span): ujson.Value =
      ujson.Obj("file" -> s.file, "start" -> s.start, "end" -> s.end, "line" -> s.line, "col" -> s.col)

    def tpe(t: Type): ujson.Value = t match
      case Type.Num   => ujson.Str("Number")
      case Type.Dec   => ujson.Str("Dec")
      case Type.Str   => ujson.Str("Str")
      case Type.Bool  => ujson.Str("Bool")
      case Type.Nil   => ujson.Str("Nil")
      case Type.Lit(v) => ujson.Obj("Literal" -> v)
      case Type.Arr(e) => ujson.Obj("Array" -> tpe(e))
      case Type.Union(ms) => ujson.Obj("Union" -> ujson.Arr.from(ms.map(tpe)))
      case Type.Obj(fs) => ujson.Obj("Obj" -> ujson.Obj.from(fs.toVector.map { case (k, v) => k -> tpe(v) }))
      case Type.Res(o, e) => ujson.Obj("ResultT" -> ujson.Arr(tpe(o), tpe(e)))
      case Type.Fn(ps, r) => ujson.Obj("FnT" -> ujson.Arr(ujson.Arr.from(ps.map(tpe)), tpe(r)))
      case Type.Var(i) => ujson.Obj("Var" -> i)
      case Type.Alias(n) => ujson.Obj("Alias" -> n)

    def value(v: Value): ujson.Value = v match
      case Value.Num(n)  => ujson.Obj("Num" -> n)
      case Value.Str(s)  => ujson.Obj("Str" -> s)
      case Value.Bool(b) => ujson.Obj("Bool" -> b)
      case Value.Nil     => ujson.Str("Nil")
      case Value.Dec(d)  => ujson.Obj("Dec" -> d.toString)
      case _             => ujson.Null

    def param(p: CParam): ujson.Value = ujson.Obj("name" -> p.name, "ty" -> tpe(p.ty))

    def pat(p: CPat): ujson.Value =
      val kind: ujson.Value = p match
        case _: CPat.Wildcard => ujson.Str("Wildcard")
        case CPat.Var(n, _) => ujson.Obj("Var" -> n)
        case CPat.Lit(v, _) => ujson.Obj("Lit" -> value(v))
        case CPat.Obj(fs, _) => ujson.Obj("Obj" -> ujson.Arr.from(fs.map { case (n, s) => ujson.Arr(n, pat(s)) }))
        case CPat.Arr(es, _) => ujson.Obj("Array" -> ujson.Arr.from(es.map(pat)))
        case CPat.Or(ps, _) => ujson.Obj("Or" -> ujson.Arr.from(ps.map(pat)))
      ujson.Obj("kind" -> kind, "span" -> span(p.span))

    def core(e: Core): ujson.Value = e match
      case Core.Lit(v, s) => ujson.Obj("Lit" -> ujson.Obj("value" -> value(v), "span" -> span(s)))
      case Core.Var(n, s) => ujson.Obj("Var" -> ujson.Obj("name" -> n, "span" -> span(s)))
      case Core.Lam(ps, r, b, pure, s) =>
        ujson.Obj("Lam" -> ujson.Obj("params" -> ujson.Arr.from(ps.map(param)), "ret" -> tpe(r), "body" -> core(b), "pure" -> pure, "span" -> span(s)))
      case Core.App(f, as, s) => ujson.Obj("App" -> ujson.Obj("f" -> core(f), "args" -> ujson.Arr.from(as.map(core)), "span" -> span(s)))
      case Core.Let(n, r, b, s) => ujson.Obj("Let" -> ujson.Obj("name" -> n, "rhs" -> core(r), "body" -> core(b), "span" -> span(s)))
      case Core.If(c, t, f, s) => ujson.Obj("If" -> ujson.Obj("cond" -> core(c), "then" -> core(t), "else_" -> core(f), "span" -> span(s)))
      case Core.Match(sc, arms, s) =>
        ujson.Obj("Match" -> ujson.Obj("scrutinee" -> core(sc),
          "arms" -> ujson.Arr.from(arms.map(a => ujson.Obj("pattern" -> pat(a.pattern), "body" -> core(a.body)))), "span" -> span(s)))
      case Core.Obj(fs, s) =>
        ujson.Obj("Obj" -> ujson.Obj("fields" -> ujson.Arr.from(fs.map { case (n, c) => ujson.Arr(n, core(c)) }), "span" -> span(s)))
      case Core.Field(o, n, s) => ujson.Obj("Field" -> ujson.Obj("obj" -> core(o), "name" -> n, "span" -> span(s)))
      case Core.EffectCall(h, ef, as, s) =>
        ujson.Obj("EffectCall" -> ujson.Obj("host" -> h, "effect" -> ef, "args" -> ujson.Arr.from(as.map(core)), "span" -> span(s)))
      case Core.Do(bs, b, s) =>
        ujson.Obj("Do" -> ujson.Obj("binds" -> ujson.Arr.from(bs.map(x => ujson.Obj("name" -> x.name, "expr" -> core(x.expr)))), "body" -> core(b), "span" -> span(s)))
      case Core.Error(m, s) => ujson.Obj("Error" -> ujson.Obj("message" -> m, "span" -> span(s)))

    def defn(d: CoreDef): ujson.Value = d match
      case CoreDef.Defn(n, ps, r, b, pure, s, p) =>
        ujson.Obj("Defn" -> ujson.Obj("name" -> n, "params" -> ujson.Arr.from(ps.map(param)), "ret" -> tpe(r), "body" -> core(b), "pure" -> pure, "span" -> span(s), "path" -> p))
      case CoreDef.TypeD(n, t, s, p) => ujson.Obj("Type" -> ujson.Obj("name" -> n, "ty" -> tpe(t), "span" -> span(s), "path" -> p))
      case CoreDef.EffectD(n, t, s, p) => ujson.Obj("Effect" -> ujson.Obj("name" -> n, "ty" -> tpe(t), "span" -> span(s), "path" -> p))
      case CoreDef.Prop(n, ps, b, s, p) =>
        ujson.Obj("Prop" -> ujson.Obj("name" -> n, "params" -> ujson.Arr.from(ps.map(param)), "body" -> core(b), "span" -> span(s), "path" -> p))
      case CoreDef.Example(a, e, s, p) => ujson.Obj("Example" -> ujson.Obj("actual" -> core(a), "expected" -> core(e), "span" -> span(s), "path" -> p))
      case CoreDef.Import(p, ns, s) => ujson.Obj("Import" -> ujson.Obj("path" -> p, "names" -> ujson.Arr.from(ns.map(ujson.Str(_))), "span" -> span(s)))
      case CoreDef.Export(ns, s) => ujson.Obj("Export" -> ujson.Obj("names" -> ujson.Arr.from(ns.map(ujson.Str(_))), "span" -> span(s)))
      case CoreDef.Error(m, s, p) => ujson.Obj("Error" -> ujson.Obj("message" -> m, "span" -> span(s), "path" -> p))

    /** span を除いた形（AST 保存の比較用）。 */
    def stripSpans(v: ujson.Value): ujson.Value = v match
      case o: ujson.Obj => ujson.Obj.from(o.obj.toVector.filter(_._1 != "span").map { case (k, x) => k -> stripSpans(x) })
      case a: ujson.Arr => ujson.Arr.from(a.arr.toVector.map(stripSpans))
      case other        => other
