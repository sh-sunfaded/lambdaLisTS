package lists.cli

import lists.module.ModuleLoader
import java.nio.file.{Files, Path, Paths}
import java.nio.charset.StandardCharsets

/** ファイルシステム I/O（CLI 側のみ）。 */
object FileLoader extends ModuleLoader:
  def cwd: String = Paths.get("").toAbsolutePath.toString
  def exists(path: String): Boolean = Files.exists(Paths.get(path))
  def read(path: String): Option[String] =
    scala.util.Try(new String(Files.readAllBytes(Paths.get(path)), StandardCharsets.UTF_8)).toOption
  def write(path: String, content: String): Either[String, Unit] =
    scala.util.Try {
      val p: Path = Paths.get(path)
      val parent = Option(p.getParent)
      parent.foreach(d => Files.createDirectories(d))
      val _ = Files.write(p, content.getBytes(StandardCharsets.UTF_8))
    }.toEither.left.map(_.getMessage)
