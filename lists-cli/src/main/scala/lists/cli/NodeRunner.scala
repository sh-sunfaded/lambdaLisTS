package lists.cli

import lists.backend.{ProcessRunner, RunOutput}
import java.nio.charset.StandardCharsets

/** Node.js 子プロセスで生成 JS を実行する（環境変数継承・stdout/stderr 取り込み）。 */
final class NodeRunner(dir: String) extends ProcessRunner:
  def runNode(ignored: String, entry: String): Either[String, RunOutput] =
    scala.util.Try {
      val pb = new ProcessBuilder("node", s"--stack-size=${NodeRunner.StackSizeKb}", entry).directory(new java.io.File(dir))
      val p = pb.start()
      p.getOutputStream.close()
      val errF = java.util.concurrent.CompletableFuture.supplyAsync(() => new String(p.getErrorStream.readAllBytes(), StandardCharsets.UTF_8))
      val out = new String(p.getInputStream.readAllBytes(), StandardCharsets.UTF_8)
      val code = p.waitFor()
      RunOutput(out, errF.get(), code)
    }.toEither.left.map(e => String.valueOf(e.getMessage))

object NodeRunner:
  /** §8.5: MAX_CALL_DEPTH=10000 段の非末尾再帰が JS 側でもネイティブのスタック溢れより先に深さ上限に達するための V8 スタック（KB）。
    * OS のメインスレッドスタック（通常 8MB）を超えない値にする。 */
  val StackSizeKb: Int = 4096
