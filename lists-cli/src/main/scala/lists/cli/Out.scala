package lists.cli

import java.io.PrintStream
import java.nio.charset.StandardCharsets

/** 標準出力/標準エラー（常に UTF-8、LF）。 */
object Out:
  private val stdout = new PrintStream(new java.io.FileOutputStream(java.io.FileDescriptor.out), false, StandardCharsets.UTF_8)
  private val stderr = new PrintStream(new java.io.FileOutputStream(java.io.FileDescriptor.err), true, StandardCharsets.UTF_8)
  def line(s: String): Unit =
    stdout.print(s)
    stdout.print("\n")
    stdout.flush()
  def err(s: String): Unit =
    stderr.print(s)
    stderr.print("\n")
