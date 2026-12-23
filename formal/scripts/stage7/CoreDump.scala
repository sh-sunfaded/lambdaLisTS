import lists.ast.*
import lists.desugar.Desugar
import lists.lexer.Lexer
import lists.parser.Parser
import lists.eval.*

/** ステージ7 差分テスト: Scala の脱糖結果（Core IR）と、インタプリタによる各 example の値を JSON で出す。 */
object CoreDump:
  def q(s: String): String = ujson.write(ujson.Str(s))
  def bits(d: Double): String = java.lang.Long.toUnsignedString(java.lang.Double.doubleToRawLongBits(d))
  def lit(v: Value): String = v match
    case Value.Num(n)  => s"""{"Num":"${bits(n)}"}"""
    case Value.Dec(d)  => s"""{"Dec":"${d.toString}"}"""
    case Value.Str(s)  => s"""{"Str":${q(s)}}"""
    case Value.Bool(b) => s"""{"Bool":$b}"""
    case Value.Nil     => "\"Nil\""
    case other         => s"""{"Unsupported":${q(other.toString)}}"""
  def pat(p: CPat): String = p match
    case _: CPat.Wildcard => "\"_\""
    case CPat.Var(n, _) => s"""{"Var":${q(n)}}"""
    case CPat.Lit(v, _) => s"""{"Lit":${lit(v)}}"""
    case CPat.Obj(fs, _) => s"""{"Obj":[${fs.map((k, s) => s"[${q(k)},${pat(s)}]").mkString(",")}]}"""
    case CPat.Arr(es, _) => s"""{"Arr":[${es.map(pat).mkString(",")}]}"""
    case CPat.Or(ps, _) => s"""{"Or":[${ps.map(pat).mkString(",")}]}"""
  def core(e: Core): String = e match
    case Core.Lit(v, _) => s"""{"Lit":${lit(v)}}"""
    case Core.Var(n, _) => s"""{"Var":${q(n)}}"""
    case Core.Lam(ps, _, b, pure, _) => s"""{"Lam":{"params":[${ps.map(p => q(p.name)).mkString(",")}],"body":${core(b)},"pure":$pure}}"""
    case Core.App(f, as, _) => s"""{"App":{"f":${core(f)},"args":[${as.map(core).mkString(",")}]}}"""
    case Core.Let(n, r, b, _) => s"""{"Let":{"name":${q(n)},"rhs":${core(r)},"body":${core(b)}}}"""
    case Core.If(c, t, f, _) => s"""{"If":{"c":${core(c)},"t":${core(t)},"e":${core(f)}}}"""
    case Core.Match(s, arms, _) => s"""{"Match":{"s":${core(s)},"arms":[${arms.map(a => s"""{"p":${pat(a.pattern)},"b":${core(a.body)}}""").mkString(",")}]}}"""
    case Core.Obj(fs, _) => s"""{"Obj":[${fs.map((k, c) => s"[${q(k)},${core(c)}]").mkString(",")}]}"""
    case Core.Field(o, n, _) => s"""{"Field":{"o":${core(o)},"n":${q(n)}}}"""
    case Core.EffectCall(h, ef, as, _) => s"""{"EffectCall":{"host":${q(h)},"eff":${q(ef)},"args":[${as.map(core).mkString(",")}]}}"""
    case Core.Do(bs, b, _) => s"""{"Do":{"binds":[${bs.map(x => s"[${q(x.name)},${core(x.expr)}]").mkString(",")}],"body":${core(b)}}}"""
    case Core.Error(m, _) => s"""{"Error":${q(m)}}"""
  def cps(s: String): String = s.codePoints.toArray.mkString(".")
  def canon(v: Value): String = v match
    case Value.Nil => "nil"
    case Value.Num(n) => if n.isNaN then "nNaN" else "n" + bits(n)
    case Value.Dec(d) => "d" + d.toString
    case Value.Str(s) => "s" + cps(s)
    case Value.Bool(b) => if b then "T" else "F"
    case Value.Arr(xs) => xs.map(canon).mkString("[", ",", "]")
    case Value.Obj(fs) => fs.toVector.map((k, x) => cps(k) + ":" + canon(x)).mkString("{", ",", "}")
    case Value.Ok(x) => "ok(" + canon(x) + ")"
    case Value.Err(x) => "err(" + canon(x) + ")"
    case _ => "fn"
  def errClass(e: EvalError): String =
    val m = e.message
    if m.contains("decimal-division-by-zero") then "E:divzero"
    else if m.contains("decimal-overflow") then "E:overflow"
    else if m.contains("再帰深さ") then "E:depth"
    else "E:other"
  def main(args: Array[String]): Unit =
    args.foreach { path =>
      val src = new String(java.nio.file.Files.readAllBytes(java.nio.file.Path.of(path)), "UTF-8")
      val (program, _) = Parser.parseProgram(Lexer.tokenize(src, path))
      val defs = Desugar.desugar(program).defs
      val g = Interp.loadDefs(defs, Interp.stdlibGlobals)
      val diags = scala.util.Try(lists.typeck.Checker.checkFile(path, lists.typeck.ModuleCache.empty, lists.cli.FileLoader)._1.diagnostics).getOrElse(Vector.empty)
      val errs = diags.filter(_.severity == lists.diag.Severity.Error)
      val errPaths = errs.map(d => d.data.flatMap(v => scala.util.Try(v("path").str).toOption))
      val fileBad = errPaths.exists(p => p.forall(x => !x.startsWith("(example")))
      def typed(p: String): Boolean = !fileBad && !errPaths.flatten.exists(x => x == p || x.startsWith(p + "."))
      val ds = defs.collect { case d: CoreDef.Defn =>
        s"""{"name":${q(d.name)},"params":[${d.params.map(p => q(p.name)).mkString(",")}],"body":${core(d.body)}}""" }
      val exs = defs.collect { case ex: CoreDef.Example =>
        val r = scala.util.Try(Interp.evalCore(ex.actual, Keys.emptyMap, g, EvSt.empty)._1) match
          case scala.util.Success(Right(v)) => canon(v)
          case scala.util.Success(Left(e)) => errClass(e)
          case scala.util.Failure(t) => "E:crash(" + t.getClass.getSimpleName + ")"
        s"""{"path":${q(ex.path)},"typed":${typed(ex.path)},"actual":${core(ex.actual)},"scala":${q(r)}}""" }
      println(s"""{"file":${q(path)},"defs":[${ds.mkString(",")}],"examples":[${exs.mkString(",")}]}""")
    }
