package lists.cli

import org.scalatest.funsuite.AnyFunSuite

import java.nio.charset.StandardCharsets
import java.nio.file.Files

/** CLI を別プロセスで起動する P0/P1 スモーク相当（詳細は scripts/lists-smoke-scala.sh）と、インタープリタ対 JS の差分テスト(T8)。 */
class CliSpec extends AnyFunSuite:

  private final case class R(code: Int, out: String)

  private def cli(stdin: String, args: String*): R = cliEnv(Map.empty, stdin, args*)

  private def cliEnv(env: Map[String, String], stdin: String, args: String*): R =
    val cmd = new java.util.ArrayList[String]()
    cmd.add(javaBin); cmd.add("-Xss512m"); cmd.add("-cp"); cmd.add(classPath); cmd.add("lists.cli.Main")
    args.foreach(a => cmd.add(a))
    val pb = new ProcessBuilder(cmd)
    env.foreach { case (k, v) => val _ = pb.environment().put(k, v) }
    val p = pb.start()
    val os = p.getOutputStream
    os.write(stdin.getBytes(StandardCharsets.UTF_8)); os.close()
    val out = new String(p.getInputStream.readAllBytes(), StandardCharsets.UTF_8)
    val err = new String(p.getErrorStream.readAllBytes(), StandardCharsets.UTF_8)

    val code = p.waitFor()
    R(code, out)

  /** 各ライブラリのコード位置から実行クラスパスを組み立てる（forked テストでは java.class.path が使えない）。 */
  private val classPath: String =
    List[Class[?]](classOf[lists.cli.Main.type], classOf[lists.diag.Diagnostic], classOf[ujson.Value], classOf[upickle.core.Visitor[?, ?]], classOf[geny.Writable], classOf[scala.collection.immutable.List[?]], classOf[scala.Tuple])
      .flatMap(c => Option(c.getProtectionDomain.getCodeSource).map(s => java.nio.file.Paths.get(s.getLocation.toURI).toString))
      .distinct.mkString(java.io.File.pathSeparator)

  private val javaBin: String = java.nio.file.Paths.get(System.getProperty("java.home"), "bin", "java").toString

  private def tmp(): String = Files.createTempDirectory("lists-cli").toString
  private val F = "tests/fixtures/"

  test("S1: compile money.ume → exit 0, [] , js+map+runtime 生成") {
    val d = tmp()
    val r = cli("", "compile", F + "money.ume", "--out", d)
    assert(r.code == 0 && r.out.trim == "[]")
    List("money.js", "money.js.map", "runtime.js").foreach(f => assert(Files.exists(java.nio.file.Paths.get(d, f)), f))
  }

  test("S3-S6: 診断の kind と exit 1") {
    val d = tmp()
    List("broken.ume" -> "parse-error", "stock.ume" -> "non-exhaustive", "effects.ume" -> "effect-violation", "mod-missing.ume" -> "import-not-found").foreach {
      case (f, k) =>
        val r = cli("", "compile", F + f, "--out", d)
        assert(r.code == 1 && r.out.contains(s""""kind":"$k""""), f)
    }
  }

  test("S14/S25/S26: 不正引数は exit 2") {
    assert(cli("", "compile", F + "money.ume", "--backend", "bogus").code == 2)
    assert(cli("", "compile", F + "money.ume", "--seed", "abc").code == 2)
    assert(cli("", "repl", "--host", "bogus").code == 2)
  }

  test("§10.5 CLI: 警告のみは exit 0、--seed は 0x の hex、LISTS_BACKEND、fmt --check、lists test") {
    val d = tmp()
    val warnOnly = java.nio.file.Paths.get(d, "w.ume")
    Files.writeString(warnOnly, "(defn f (n : number) : number (match n [_ 1] [0 2]))\n")
    val w = cli("", "compile", warnOnly.toString, "--out", d)
    assert(w.code == 0 && w.out.contains("redundant-arm"), w.out)
    assert(cli("", "compile", F + "money.ume", "--out", d, "--seed", "0x5EED1A7C2B219D4F").code == 0)
    assert(cli("", "compile", F + "money.ume", "--out", d, "--seed", "42").code == 2)
    assert(cli("", "repl", "--seed", "0x2a").code == 0)
    val mock = cliEnv(Map("LISTS_BACKEND" -> "mock"), "", "compile", F + "money.ume", "--out", tmp())
    assert(mock.code == 0)
    val bogus = cliEnv(Map("LISTS_BACKEND" -> "bogus"), "", "compile", F + "money.ume", "--out", d)
    assert(bogus.code == 2)
    val messy = java.nio.file.Paths.get(d, "messy.ume")
    Files.writeString(messy, "(defn   f () : number    1)\n")
    val chk = cli("", "fmt", "--check", messy.toString)
    assert(chk.code == 1 && chk.out.contains("messy.ume"), chk.out)
    assert(Files.readString(messy) == "(defn   f () : number    1)\n")
    val t = cli("", "test", F + "money.ume")
    assert(t.code == 0 && t.out.contains("\"seed\":\"0x5EED1A7C2B219D4F\""), t.out)
    val bad = java.nio.file.Paths.get(d, "bad.ume")
    Files.writeString(bad, "(defn f () : number 1)\n(example (f) => 2)\n")
    assert(cli("", "test", bad.toString).code == 1)
  }

  test("fmt: 冪等で、パースエラーは exit 1") {
    val f = java.nio.file.Paths.get(tmp(), "m.ume")
    Files.writeString(f, Files.readString(java.nio.file.Paths.get(F + "money.ume")))
    assert(cli("", "fmt", f.toString).code == 0)
    val a = Files.readString(f)
    assert(cli("", "fmt", f.toString).code == 0)
    assert(Files.readString(f) == a)
    assert(cli("", "fmt", F + "broken.ume").code == 1)
  }

  test("REPL: eval / type-of / quit") {
    val r = cli(
      """{"id":1,"op":"eval","src":"(defn f (x : number) : number x)"}""" + "\n" +
        """{"id":2,"op":"type-of","src":"f"}""" + "\n" + """{"id":3,"op":"quit"}""" + "\n", "repl")
    assert(r.code == 0)
    val ls = r.out.linesIterator.filter(_.trim.nonEmpty).toVector
    assert(ls.length == 2 && ls.forall(l => ujson.read(l)("ok").bool))
  }

  private def examples(out: String): Vector[String] = out.linesIterator.filter(_.startsWith("example ")).toVector

  test("T8: インタープリタ(mock)と Node 上の生成 JS の example 値が一致") {
    List("decimal-edge", "deep-add", "do-io", "effect-run", "fact", "stdlib-edge", "tail-self", "tail-mutual", "option-raw", "result-combinators", "jsname-edge").foreach { n =>
      val js = cli("", "run", "--backend", "js", F + n + ".ume")
      val mk = cli("", "run", "--backend", "mock", F + n + ".ume")
      assert(js.code == 0 && mk.code == 0, n)
      val jsEx = examples(js.out)
      val mkEx = examples(mk.out)
      assert(jsEx.takeRight(mkEx.length) == mkEx, n)
    }
  }

  test("T8: 生成 JS を Node で直接実行（S17/S19/S20 相当）") {
    val d = tmp()
    assert(cli("", "compile", F + "stdlib-edge.ume", "--out", d).code == 0)
    val p = new ProcessBuilder("node", java.nio.file.Paths.get(d, "stdlib-edge.js").toString).redirectErrorStream(true).start()
    val out = new String(p.getInputStream.readAllBytes(), StandardCharsets.UTF_8)
    assert(p.waitFor() == 0)
    assert(out.linesIterator.count(_.contains(": ok")) == 70)
  }
