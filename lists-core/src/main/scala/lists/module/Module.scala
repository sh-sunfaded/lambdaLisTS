package lists.module

import lists.diag.*

/** ファイルシステム抽象。core は I/O を持たず、CLI/テストがこの trait を実装して注入する（§3.8）。 */
trait ModuleLoader:
  /** import 解決用のカレントディレクトリ（相対ファイル名を絶対化するため）。 */
  def cwd: String
  def exists(path: String): Boolean
  def read(path: String): Option[String]

object ModuleLoader:
  /** 何も読めないローダ（単一ソースの検査用）。 */
  val none: ModuleLoader = new ModuleLoader:
    def cwd: String = ""
    def exists(path: String): Boolean = false
    def read(path: String): Option[String] = None

  /** メモリ上のファイル群（テスト用）。 */
  def fromMap(files: Map[String, String]): ModuleLoader = fromMapIn(files, "")

  def fromMapIn(files: Map[String, String], dir: String): ModuleLoader = new ModuleLoader:
    def cwd: String = dir
    def exists(path: String): Boolean = files.contains(path)
    def read(path: String): Option[String] = files.get(path)

/** import パス解決（§3.8）: `./` `../` の相対のみ。`.ume` を補う。 */
object ModulePaths:
  private def normalize(path: String): String =
    val abs = path.startsWith("/")
    val segs = path.split('/').toVector.filter(s => s.nonEmpty && s != ".")
    val out = segs.foldLeft(Vector.empty[String]) { (acc, s) =>
      if s == ".." then acc.dropRight(1) else acc :+ s
    }
    (if abs then "/" else "") + out.mkString("/")

  def resolveImportPath(fromFile: String, importPath: String, cwd: String): Option[String] =
    if !importPath.startsWith("./") && !importPath.startsWith("../") then None
    else
      val parent = fromFile.lastIndexOf('/') match
        case -1 => ""
        case 0  => "/"
        case i  => fromFile.substring(0, i)
      val joined = if parent.isEmpty then importPath else parent + "/" + importPath
      val absolute = if joined.startsWith("/") || cwd.isEmpty then joined else cwd + "/" + joined
      val s = normalize(absolute)
      Some(if s.endsWith(".ume") then s else s + ".ume")

final case class ModuleInfo(exports: Vector[String], valueNames: Set[String], typeNames: Set[String], effectNames: Set[String])

object ModuleDiags:
  def importNotFound(span: Span, importPath: String, path: String): Diagnostic =
    Diagnostic.errorData(DiagKind.ImportNotFound, span, s"import 先が見つかりません: '$importPath'",
      ujson.Obj("path" -> path, "import" -> importPath))

  def moduleCycle(span: Span, importPath: String, path: String): Diagnostic =
    Diagnostic.errorData(DiagKind.ModuleCycle, span, s"循環 import です: '$importPath'",
      ujson.Obj("path" -> path, "import" -> importPath))

  def notExported(span: Span, name: String, importPath: String, path: String): Diagnostic =
    Diagnostic(DiagKind.NotExported, Severity.Error, span, s"'$name' は '$importPath' で export されていません (§3.8)",
      Some(ujson.Obj("path" -> path, "name" -> name, "import" -> importPath)), Some(Patch.Insert(path, name)))

  def checkImportNames(info: ModuleInfo, names: Vector[String], span: Span, importPath: String, path: String): Vector[Diagnostic] =
    names.flatMap { name =>
      if info.typeNames.contains(name) then Vector.empty
      else if info.valueNames.contains(name) || info.effectNames.contains(name) then
        if info.exports.contains(name) then Vector.empty else Vector(notExported(span, name, importPath, path))
      else
        Vector(Diagnostic.errorData(DiagKind.UnboundSymbol, span, s"モジュール '$importPath' に '$name' が存在しません",
          ujson.Obj("path" -> path, "name" -> name)))
    }
