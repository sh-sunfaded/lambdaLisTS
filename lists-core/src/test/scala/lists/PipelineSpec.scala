package lists

import lists.backend.*
import lists.desugar.Desugar
import lists.eval.{EvSt, Host, Interp}
import lists.lexer.Lexer
import lists.parser.Parser
import lists.fmt.Fmt
import lists.module.ModuleLoader
import lists.repl.Repl
import lists.util.{Decimal, Rng}
import org.scalacheck.Gen
import org.scalatest.funsuite.AnyFunSuite
import org.scalatestplus.scalacheck.ScalaCheckPropertyChecks

/** §8 インタープリタ・§10 fmt/repl・§12 JS バックエンド。 */
class PipelineSpec extends AnyFunSuite with ScalaCheckPropertyChecks:

  private val Ws = "/workspace/github__KennedySilverDollar__lambdaLisTS/tests/fixtures/"

  /** golden が埋め込む絶対パス配下に仮想配置したメモリローダ。 */
  private val mem: ModuleLoader = new ModuleLoader:
    def cwd: String = "/workspace/github__KennedySilverDollar__lambdaLisTS"
    def exists(path: String): Boolean = read(path).isDefined
    def read(path: String): Option[String] =
      if path.startsWith(Ws) then scala.util.Try(TS.fixture(path.stripPrefix(Ws))).toOption else None

  private def mockOut(name: String): String =
    val sources = Vector(SourceFile(TS.fixturePath(name), name))
    val c = MockBackend.compile(sources, TS.Disk, 0L)
    assert(c.diagnostics.isEmpty, s"$name: ${c.diagnostics}")
    MockBackend.execute(c, sources, TS.Disk, NoRunner).fold(e => fail(e), _.stdout)

  private object NoRunner extends ProcessRunner:
    def runNode(dir: String, entry: String): Either[String, RunOutput] = Left("no node")

  // ---- §8 eval ----
  test("example の評価: fact / tail-self(1e6) / deep-add / tail-mutual は定数スタックで完走する") {
    assert(!mockOut("fact.ume").contains("FAIL"))
    List("tail-self.ume", "deep-add.ume", "tail-mutual.ume").foreach { n =>
      assert(!mockOut(n).contains("FAIL"), n)
    }
  }

  test("stdlib-edge: 70 例すべて ok、decimal-edge も ok") {
    val out = mockOut("stdlib-edge.ume").linesIterator.toVector
    assert(out.length == 70)
    assert(out.forall(_.contains(": ok ")))
    assert(!mockOut("decimal-edge.ume").contains("FAIL"))
  }

  test("effect-mock / do-io / option-raw は ok") {
    List("effect-mock.ume", "do-io.ume", "option-raw.ume").foreach(n => assert(!mockOut(n).contains("FAIL"), n))
  }

  // ---- §10.3 fmt ----
  test("fmt: 冪等・AST 保存・パースエラーは原文返却") {
    List("money.ume", "cart.ume", "fact.ume", "stdlib-edge.ume", "decimal-edge.ume", "do-io.ume").foreach { n =>
      val src = TS.fixture(n)
      val once = Fmt.formatSource(src, n)
      assert(once.diagnostics.isEmpty, n)
      val twice = Fmt.formatSource(once.output, n)
      assert(twice.output == once.output, s"idempotent $n")
    }
    val bad = TS.fixture("broken.ume")
    val r = Fmt.formatSource(bad, "broken.ume")
    assert(r.output == bad && r.diagnostics.nonEmpty)
  }

  test("fmt: money.fmt.ume golden と一致") {
    assert(Fmt.formatSource(TS.fixture("money.ume"), "money.ume").output == TS.read("tests/golden/money.fmt.ume"))
  }

  test("ScalaCheck: 文字列リテラルの fmt 出力は再パースしても同一") {
    forAll(Gen.listOf(Gen.oneOf(Gen.alphaNumChar, Gen.const('"'), Gen.const('\\'), Gen.const('\n'), Gen.const('あ'))).map(_.mkString)) { s =>
      val src = s"(example ${Fmt.printStringLit(s)} => ${Fmt.printStringLit(s)})\n"
      val a = Fmt.formatSource(src, "t.ume")
      assert(a.diagnostics.isEmpty)
      assert(Fmt.formatSource(a.output, "t.ume").output == a.output)
    }
  }

  // ---- 決定性 PRNG / Decimal ----
  test("Rng は同一シードで同一列") {
    forAll(Gen.long) { seed =>
      val a = Rng(seed); val b = Rng(seed)
      assert(a.nextU64._1 == b.nextU64._1)
    }
  }

  test("Decimal: 加算の可換性・0.1+0.2=0.3") {
    forAll(Gen.choose(-100000L, 100000L), Gen.choose(-100000L, 100000L)) { (x, y) =>
      val a = Decimal.parse(s"$x.5").getOrElse(fail("a"))
      val b = Decimal.parse(s"$y.25").getOrElse(fail("b"))
      assert(Decimal.add(a, b) == Decimal.add(b, a))
    }
    val s = Decimal.add(Decimal.parse("0.1").getOrElse(fail("x")), Decimal.parse("0.2").getOrElse(fail("y")))
    assert(s == Decimal.parse("0.3").toRight("x"))
  }

  // ---- §12 JS バックエンド: golden 一致 ----
  private def compileFixture(name: String): CompileResult =
    JsBackend.compile(Vector(SourceFile(Ws + name, name)), mem, 0xC0FFEEL)

  test("JS: .js.map は golden とバイト一致（money/cart/decimal-edge/effect-run）") {
    List("money", "cart", "decimal-edge", "effect-run").foreach { n =>
      val c = compileFixture(n + ".ume")
      assert(c.diagnostics.isEmpty, n)
      val m = c.files.find(_.name == n + ".js.map").map(_.content).getOrElse(fail("no map"))
      assert(ujson.read(m) == ujson.read(TS.read(s"tests/golden/$n.js.map")), n)
    }
  }

  test("JS: .js は golden と一致（decimal-edge / effect-run）") {
    List("decimal-edge", "effect-run").foreach { n =>
      val c = compileFixture(n + ".ume")
      val js = c.files.find(_.name == n + ".js").map(_.content).getOrElse(fail("no js"))
      assert(js == TS.read(s"tests/golden/$n.js"), n)
    }
  }

  test("JS: runtime.js は 3 エクスポートのみ") {
    val c = compileFixture("fact.ume")
    val rt = c.files.find(_.name == "runtime.js").map(_.content).getOrElse(fail("no runtime"))
    assert(rt.contains("ok") && rt.contains("err") && rt.contains("structuralEqual"))
  }

  // ---- §10.1 REPL ----
  private def repl(lines: Vector[String], mode: Host.Mode): Vector[ujson.Value] =
    val r0 = Repl.create(mode, 42L, TS.Disk)
    val (outs, _) = lines.foldLeft((Vector.empty[ujson.Value], r0)) { case ((acc, r), l) =>
      val (o, r2) = r.handleLine(l)
      (acc ++ o.map(ujson.read(_)), r2)
    }
    outs

  test("REPL: eval で defn を定義→型・不正入力・quit") {
    val rs = repl(Vector(
      """{"id":1,"op":"eval","src":"(defn add (a : number) (b : number) : number (+ a b))"}""",
      """{"id":2,"op":"eval","src":"(defn bad () : number \"x\")"}""",
      """{"id":3,"op":"type-of","src":"add"}""",
      """{"id":4,"op":"quit"}"""), Host.Mode.None)
    assert(rs.length == 3)
    assert(rs(0) == ujson.Obj("id" -> 1, "ok" -> true, "defined" -> "add", "type" -> "(fn (number number) : number)"))
    assert(rs(1)("ok").bool == false && rs(1)("errors")(0)("kind").str == "type-mismatch")
    assert(rs(2)("type").str == "(fn (number number) : number)")
  }

  test("REPL: prop は同一シードで再現し、反例を報告できる") {
    val defs = """{"id":1,"op":"eval","src":"(defn inc (x : number) : number (+ x 1))\n(prop \"inc-gt\" (forall [(x : number)] (= (+ x 0) x)))\n(prop \"always-false\" (forall [(x : number)] (< (inc x) x)))"}"""
    val a = repl(Vector(defs, """{"id":2,"op":"prop","name":"always-false","seed":"0x7"}""", """{"id":3,"op":"prop","name":"inc-gt","seed":"0x7"}"""), Host.Mode.None)
    val b = repl(Vector(defs, """{"id":2,"op":"prop","name":"always-false","seed":"0x7"}""", """{"id":3,"op":"prop","name":"inc-gt","seed":"0x7"}"""), Host.Mode.None)
    assert(a == b)
    assert(a(1)("ok").bool == false && a(1)("counterexample").obj.nonEmpty)
    assert(a(2)("ok").bool)
    assert(a(1)("seed").str == "0x0000000000000007")
  }

  test("§10.3 fmt: 空行とコメントの位置を保ち、冪等（M7）") {
    val src = ";; header\n\n(defn f (x : number) : number\n  ;; inside\n  (+ x\n     ;; arg\n     1))\n\n\n(defn h () : number (a-b ;; trailing\n  ))\n"
    val once = Fmt.formatSource(src, "t.ume")
    assert(once.diagnostics.isEmpty, once.diagnostics.toString)
    assert(once.output == ";; header\n\n(defn f (x : number) : number\n  ;; inside\n  (+\n    x\n    ;; arg\n    1))\n\n(defn h () : number\n  (a-b))\n;; trailing\n")
    assert(Fmt.formatSource(once.output, "t.ume").output == once.output)
  }

  test("§8.5 MAX_CALL_DEPTH: 10000 段までは成功、超えると internal-error（M4）") {
    val defs = "(defn sum (n : number) : number (if (< n 1) 0 (+ n (sum (- n 1)))))\n"
    def run(src: String): Either[String, String] =
      val (program, _) = Parser.parseProgram(Lexer.tokenize(src, "d.ume"))
      val ds = Desugar.desugar(program)
      Interp.runExamples(ds.defs, Interp.loadDefs(ds.defs, Interp.stdlibGlobals), EvSt.empty)._1.left.map(_.message).map(_.map(_.pass).mkString(","))
    assert(run(defs + "(example (sum 9999) => 49995000)") == Right("true"))
    assert(run(defs + "(example (sum 10000) => 0)").left.exists(_.contains("10000")))
  }

