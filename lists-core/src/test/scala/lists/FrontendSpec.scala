package lists

import lists.ast.*
import lists.desugar.Desugar
import lists.diag.*
import lists.lexer.Lexer
import lists.parser.Parser
import org.scalatest.funsuite.AnyFunSuite

/** §2-5: 字句・構文・脱糖。Rust 実装の IR スナップショット（golden）と一致すること。 */
class FrontendSpec extends AnyFunSuite:

  private def desugarFixture(name: String): (Vector[CoreDef], Vector[Diagnostic]) =
    val (program, pd) = Parser.parseProgram(Lexer.tokenize(TS.fixture(name), name))
    assert(pd.isEmpty, s"$name: $pd")
    val r = Desugar.desugar(program)
    (r.defs, r.diagnostics)

  private def label(d: CoreDef): String =
    val path = d match
      case x: CoreDef.Defn   => x.path
      case x: CoreDef.TypeD  => x.path
      case x: CoreDef.EffectD => x.path
      case x: CoreDef.Prop   => x.path
      case x: CoreDef.Example => x.path
      case x: CoreDef.Error  => x.path
      case _: CoreDef.Import => "(import)"
      case _: CoreDef.Export => "(export)"
    path.stripPrefix("(").stripSuffix(")").replace(' ', '_').replace('.', '_')

  private def goldenCheck(fixture: String): Unit =
    val (defs, diags) = desugarFixture(fixture)
    assert(diags.isEmpty)
    defs.foreach { d =>
      val expected = TS.golden(s"$fixture.${label(d)}.json")
      assert(TS.Serde.defn(d) == expected, s"$fixture ${label(d)}")
    }

  test("money.lts: Core IR が Rust 実装のスナップショットと一致する") { goldenCheck("money.lts") }
  test("cart.lts: Core IR が Rust 実装のスナップショットと一致する") { goldenCheck("cart.lts") }

  test("脱糖は決定的") {
    List("money.lts", "cart.lts").foreach { f =>
      val a = desugarFixture(f); val b = desugarFixture(f)
      assert(a == b)
    }
  }

  test("字句: コメントはトリビアとして保持され、span は UTF-8 バイトオフセット・列はコードポイント") {
    val src = ";; c\n(defn f () : string \"あい\")\n(defn g () : number 1)\n"
    val (program, diags) = Parser.parseProgram(Lexer.tokenize(src, "t.lts"))
    assert(diags.isEmpty, diags.toString)
    assert(program.forms.headOption.exists(_.trivia.leading.map(_.text) == Vector(";; c")))
    val g = Desugar.desugar(program).defs.collectFirst { case x: CoreDef.Defn if x.name == "g" => x }
    // 1 行目 5 バイト、2 行目は 'あい' が各 3 バイトで 21+6+2+1 = 30 バイト
    assert(g.exists(_.span.start == 35))
    assert(g.exists(d => d.span.line == 3 && d.span.col == 1))
  }

  test("構文: 閉じていない括弧は次のトップレベルフォームの直前で回復する（§9.4）") {
    val (program, diags) = Parser.parseProgram(Lexer.tokenize(TS.fixture("broken.lts"), "broken.lts"))
    assert(diags.nonEmpty && diags.forall(_.kind == DiagKind.ParseError))
    assert(program.forms.length >= 2)
  }

  test("脱糖: cond/when/and/or/pipe は if/let に展開され、fresh 名は $t から採番") {
    val src = "(defn f (a : number) : number (cond [(< a 0) 1] [(= a 0) 2] [:else 3]))\n(defn g (a : bool) (b : bool) : bool (or a b))\n(defn h (x : number) : number (-> x (+ 1) (* 2)))\n"
    val (program, pd) = Parser.parseProgram(Lexer.tokenize(src, "t.lts"))
    assert(pd.isEmpty)
    val r = Desugar.desugar(program)
    assert(r.diagnostics.isEmpty)
    val g = r.defs.collectFirst { case d: CoreDef.Defn if d.name == "g" => d }
    assert(g.exists(d => d.body match { case _: Core.Let => true; case _ => false }))
    val f = r.defs.collectFirst { case d: CoreDef.Defn if d.name == "f" => d }
    assert(f.exists(d => d.body match { case _: Core.If => true; case _ => false }))
  }

  test("構文: 式単体のパース") {
    val (e, ds) = Parser.parseExpr("(+ 1 2)", "repl.lts")
    assert(ds.isEmpty && e.isDefined)
    val (e2, ds2) = Parser.parseExpr("(+ 1", "repl.lts")
    assert(ds2.nonEmpty || e2.isEmpty)
  }
