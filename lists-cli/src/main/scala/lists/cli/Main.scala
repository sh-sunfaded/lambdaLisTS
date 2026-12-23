package lists.cli

import lists.backend.{Backends, SourceFile}
import lists.diag.{DiagJson, DiagKind, Diagnostic, Span}
import lists.typeck.{Checker, ModuleCache}
import lists.util.Rng

object Main:
  def main(args: Array[String]): Unit =
    val result = new java.util.concurrent.atomic.AtomicInteger(0)
    val t = new Thread(Thread.currentThread.getThreadGroup, () => result.set(run(args.toVector)), "lists-main", 1L << 29)
    t.start()
    t.join()
    sys.exit(result.get)

  def run(args: Vector[String]): Int =
    args match
      case "check" +: files =>
        val diags = files.foldLeft((Vector.empty[lists.diag.Diagnostic], ModuleCache.empty)) { case ((acc, cache), f) =>
          val (r, c2) = Checker.checkFile(f, cache, FileLoader)
          (acc ++ r.diagnostics, c2)
        }._1
        Out.line(ujson.write(DiagJson.diagnostics(diags), indent = 2))
        if diags.exists(_.severity == lists.diag.Severity.Error) then 1 else 0
      case "compile" +: rest => compile(rest)
      case "run" +: rest     => runCmd(rest)
      case "fmt" +: files    => fmtCmd(files)
      case "repl" +: rest    => replCmd(rest)
      case "test" +: rest    => testCmd(rest)
      case _ =>
        Out.err("usage: lists <compile|fmt|repl|check|run|test> ...")
        2

  /** `run [--backend js|mock] files…`: コンパイルして実行し、標準出力をそのまま出す（差分テスト用）。 */
  private def runCmd(args: Vector[String]): Int =
    val (backendName, files) = args match
      case "--backend" +: b +: fs => (b, fs)
      case fs                     => (defaultBackend, fs)
    Backends.lookup(backendName) match
      case None =>
        Out.err(s"unknown backend '$backendName'")
        2
      case Some(backend) =>
        val entryFiles = files.flatMap(f => lists.backend.Closure.sources(f, FileLoader)).distinct
        val sources = entryFiles.map(f => SourceFile(f, baseName(f)))
        val tmp = java.nio.file.Files.createTempDirectory("lists-run").toString
        val result = backend.compile(sources, FileLoader, Rng.DefaultSeed)
        result.files.foreach(f => FileLoader.write(tmp + "/" + f.name, f.content))
        if hasError(result.diagnostics) then
          Out.line(compactDiags(result.diagnostics))
          1
        else
          backend.execute(result, sources, FileLoader, new NodeRunner(tmp)) match
            case Left(e) =>
              Out.err(e)
              2
            case Right(o) =>
              Out.line(o.stdout.stripSuffix("\n"))
              if o.stderr.nonEmpty then Out.err(o.stderr)
              o.code

  /** `fmt files… [--check]`: 各ファイルを整形して上書き。診断があるファイルは変更しない。
    * `--check` はファイルを書き換えず、未整形のファイルを `{"diagnostics":[...],"unformatted":[...]}` で報告する。 */
  private def fmtCmd(args: Vector[String]): Int =
    val check = args.contains("--check")
    val files = args.filterNot(_ == "--check")
    val results = files.map { f =>
      FileLoader.read(f) match
        case None => (f, Vector(Diagnostic.error(DiagKind.ImportNotFound, Span(f, 0, 0, 1, 1), s"ファイルを読めません: '$f'")), false)
        case Some(src) =>
          val r = lists.fmt.Fmt.formatSource(src, f)
          val changed = r.diagnostics.isEmpty && r.output != src
          if !check && changed then FileLoader.write(f, r.output).left.foreach(e => Out.err(s"write error: $e"))
          (f, r.diagnostics, changed)
    }
    val diags = results.flatMap(_._2)
    if check then
      val unformatted = results.collect { case (f, _, true) => f }
      Out.line(lists.eval.JsonOut.obj("diagnostics" -> compactDiags(diags),
        "unformatted" -> lists.eval.JsonOut.arr(unformatted.map(lists.eval.JsonOut.str))))
      if diags.isEmpty && unformatted.isEmpty then 0 else 1
    else
      Out.line(compactDiags(diags))
      if diags.isEmpty then 0 else 1

  /** `test file [--seed 0x…]`: example と全 prop をインタプリタで評価し、応答を 1 行 1 JSON で出す。失敗があれば 1。 */
  private def testCmd(args: Vector[String]): Int =
    @scala.annotation.tailrec
    def parse(rest: List[String], files: Vector[String], seed: Option[Long]): Either[String, (Vector[String], Option[Long])] = rest match
      case "--seed" :: v :: tl => Rng.parseSeed(v) match
          case Some(n) => parse(tl, files, Some(n))
          case None    => Left(s"error: invalid value '$v' for '--seed <SEED>' (expected 0x-prefixed hex)")
      case f :: tl => parse(tl, files :+ f, seed)
      case Nil     => Right((files, seed))
    parse(args.toList, Vector.empty, None) match
      case Left(e) =>
        Out.err(e)
        2
      case Right((files, _)) if files.isEmpty =>
        Out.err("usage: lists test <file.ume> [--seed <hex>]")
        2
      case Right((files, seed)) =>
        val oks = files.map { f =>
          val (lines, ok) = lists.repl.Repl.runTests(f, seed.getOrElse(Rng.DefaultSeed), FileLoader)
          lines.foreach(Out.line)
          ok
        }
        if oks.forall(identity) then 0 else 1

  /** `repl [--host none|mock] [--seed N]`: stdin の JSON Lines を処理し、応答を 1 行 1 JSON で返す。 */
  private def replCmd(args: Vector[String]): Int =
    @scala.annotation.tailrec
    def parse(rest: List[String], host: String, seed: Option[Long]): Either[String, (String, Option[Long])] = rest match
      case "--host" :: v :: tl => parse(tl, v, seed)
      case "--seed" :: v :: tl =>
        Rng.parseSeed(v) match
          case Some(n) => parse(tl, host, Some(n))
          case None    => Left(s"invalid --seed '$v' (expected 0x-prefixed hex)")
      case Nil                 => Right((host, seed))
      case other :: _          => Left(s"unexpected argument '$other'")
    parse(args.toList, "none", None) match
      case Left(e) =>
        Out.err(s"repl error: $e")
        2
      case Right((host, seed)) =>
        lists.eval.Host.Mode.parse(host) match
          case None =>
            Out.err(s"repl error: unknown --host '$host' (available: none, mock)")
            2
          case Some(mode) =>
            val reader = new java.io.BufferedReader(new java.io.InputStreamReader(System.in, java.nio.charset.StandardCharsets.UTF_8))
            val lines = Iterator.continually(Option(reader.readLine())).takeWhile(_.isDefined).flatten.map(_.trim).filter(_.nonEmpty)
            @scala.annotation.tailrec
            def loop(repl: lists.repl.Repl): Unit =
              if lines.hasNext then
                repl.handleLine(lines.next()) match
                  case (Some(resp), next) =>
                    Out.line(resp)
                    loop(next)
                  case (None, _) => ()
            loop(lists.repl.Repl.create(mode, seed.getOrElse(Rng.DefaultSeed), FileLoader))
            0

  private def hasError(ds: Vector[Diagnostic]): Boolean = ds.exists(_.severity == lists.diag.Severity.Error)

  /** `--backend` 未指定時のバックエンド（§10.5: 環境変数 `LISTS_BACKEND`、なければ `js`）。 */
  private def defaultBackend: String = sys.env.get("LISTS_BACKEND").filter(_.nonEmpty).getOrElse("js")

  private def compactDiags(ds: Vector[Diagnostic]): String = lists.eval.JsonOut.diagnosticsDeclared(DiagJson.diagnostics(ds))

  private def parentOf(path: String): String =
    val i = path.lastIndexOf('/')
    if i < 0 then "." else if i == 0 then "/" else path.substring(0, i)

  private def baseName(path: String): String = path.substring(path.lastIndexOf('/') + 1)

  /** `compile files… [--out dir] [--backend js|mock] [--seed N]` */
  private def compile(args: Vector[String]): Int =
    final case class Opts(files: Vector[String], out: Option[String], backend: String, seed: Option[Long], badSeed: Option[String])
    @scala.annotation.tailrec
    def parse(rest: List[String], o: Opts): Opts = rest match
      case "--out" :: v :: tl     => parse(tl, o.copy(out = Some(v)))
      case "--backend" :: v :: tl => parse(tl, o.copy(backend = v))
      case "--seed" :: v :: tl    =>
        Rng.parseSeed(v) match
          case Some(n) => parse(tl, o.copy(seed = Some(n)))
          case None    => parse(tl, o.copy(badSeed = Some(v)))
      case f :: tl                => parse(tl, o.copy(files = o.files :+ f))
      case Nil                    => o
    val opts = parse(args.toList, Opts(Vector.empty, None, defaultBackend, None, None))
    Backends.lookup(opts.backend) match
      case _ if opts.badSeed.isDefined =>
        Out.err(s"error: invalid value '${opts.badSeed.getOrElse("")}' for '--seed <SEED>' (expected 0x-prefixed hex)")
        2
      case None =>
        val d = Diagnostic.error(DiagKind.ImportNotFound, Span(opts.backend, 0, 0, 1, 1),
          s"unknown backend '${opts.backend}' (available: ${Backends.names.mkString(", ")})")
        Out.line(compactDiags(Vector(d)))
        2
      case Some(backend) =>
        val sources = opts.files.map(f => SourceFile(f, baseName(f)))
        val outDir = opts.out.orElse(opts.files.headOption.map(parentOf)).getOrElse(".")
        val result = backend.compile(sources, FileLoader, opts.seed.getOrElse(Rng.DefaultSeed))
        val written = result.files.map(f => FileLoader.write(outDir + "/" + f.name, f.content))
        written.collectFirst { case Left(e) => e }.foreach(e => Out.err(s"write error: $e"))
        Out.line(compactDiags(result.diagnostics))
        if hasError(result.diagnostics) then 1 else 0
