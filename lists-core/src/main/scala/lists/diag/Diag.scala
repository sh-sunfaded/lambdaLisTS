package lists.diag

/** ソース位置（§2.4）。start/end は UTF-8 バイトオフセット、line/col は 1 始まり（col はコードポイント単位）。 */
final case class Span(file: String, start: Int, end: Int, line: Int, col: Int):
  /** this の開始位置から other の終了位置までを覆う span。 */
  def to(other: Span): Span = Span(file, start, other.end, line, col)

object Span:
  val empty: Span = Span("", 0, 0, 1, 1)

/** 診断の種別（§9.1）。`name` は機械可読な kebab-case。 */
enum DiagKind(val name: String):
  case ParseError extends DiagKind("parse-error")
  case TypeMismatch extends DiagKind("type-mismatch")
  case UnboundSymbol extends DiagKind("unbound-symbol")
  case NonExhaustive extends DiagKind("non-exhaustive")
  case RedundantArm extends DiagKind("redundant-arm")
  case EffectViolation extends DiagKind("effect-violation")
  case UnknownEffect extends DiagKind("unknown-effect")
  case ArityMismatch extends DiagKind("arity-mismatch")
  case NameConvention extends DiagKind("name-convention")
  case DuplicateDefinition extends DiagKind("duplicate-definition")
  case TypeSyntaxError extends DiagKind("type-syntax-error")
  case ImportNotFound extends DiagKind("import-not-found")
  case NotExported extends DiagKind("not-exported")
  case ModuleCycle extends DiagKind("module-cycle")
  case DecimalDivisionByZero extends DiagKind("decimal-division-by-zero")
  case DecimalOverflow extends DiagKind("decimal-overflow")
  case InternalError extends DiagKind("internal-error")

enum Severity(val name: String):
  case Error extends Severity("error")
  case Warning extends Severity("warning")

/** パッチテンプレート（§9.2）。 */
enum Patch:
  case Replace(path: String, template: String)
  case Insert(path: String, template: String)
  case Delete(path: String)

/** 構造化診断（§9.2）。 */
final case class Diagnostic(
    kind: DiagKind,
    severity: Severity,
    span: Span,
    message: String,
    data: Option[ujson.Value],
    fix: Option[Patch]
)

object Diagnostic:
  def error(kind: DiagKind, span: Span, message: String): Diagnostic =
    Diagnostic(kind, Severity.Error, span, message, None, None)

  def errorData(kind: DiagKind, span: Span, message: String, data: ujson.Value): Diagnostic =
    Diagnostic(kind, Severity.Error, span, message, Some(data), None)

  def parseError(span: Span, message: String): Diagnostic =
    error(DiagKind.ParseError, span, message)

/** 診断列の正規化（§9）: 完全一致の重複を除き、字句エラーの範囲を覆う「不正なトークン」報告（同じ原因の二重報告）を落とし、
  * ファイル・開始位置・終了位置の順に安定ソートする（同位置では元の順を保つ）。 */
object Diagnostics:
  private val InvalidToken = "不正なトークンです"

  def normalize(ds: Vector[Diagnostic]): Vector[Diagnostic] =
    val dedup = ds.foldLeft((Vector.empty[Diagnostic], Set.empty[String])) { case ((out, seen), d) =>
      val key = ujson.write(DiagJson.diagnostic(d))
      if seen.contains(key) then (out, seen) else (out :+ d, seen + key)
    }._1
    val lexed = dedup.filter(d => d.kind == DiagKind.ParseError && d.message != InvalidToken).map(_.span)
    def covered(s: Span): Boolean = lexed.exists(l => l.file == s.file && l.start >= s.start && l.end <= s.end)
    val pruned = dedup.filterNot(d => d.kind == DiagKind.ParseError && d.message == InvalidToken && covered(d.span))
    pruned.zipWithIndex.sortBy { case (d, i) => (d.span.file, d.span.start, d.span.end, i) }.map(_._1)

/** 診断を蓄積しながら値を返す Writer。ミュータブル状態なしで出力順（決定性）を保つ。 */
final case class Wr[+A](value: A, diags: Vector[Diagnostic]):
  def map[B](f: A => B): Wr[B] = Wr(f(value), diags)
  def flatMap[B](f: A => Wr[B]): Wr[B] =
    val w = f(value)
    Wr(w.value, diags ++ w.diags)
  def withFilter(p: A => Boolean): Wr[A] = this

object Wr:
  def pure[A](a: A): Wr[A] = Wr(a, Vector.empty)
  def tell(d: Diagnostic): Wr[Unit] = Wr((), Vector(d))
  def tellAll(ds: Vector[Diagnostic]): Wr[Unit] = Wr((), ds)
  def sequence[A](xs: Iterable[Wr[A]]): Wr[Vector[A]] =
    xs.foldLeft(pure(Vector.empty[A])) { (acc, w) => acc.flatMap(v => w.map(a => v :+ a)) }
  def traverse[A, B](xs: Iterable[A])(f: A => Wr[B]): Wr[Vector[B]] =
    xs.foldLeft(pure(Vector.empty[B])) { (acc, a) => acc.flatMap(v => f(a).map(b => v :+ b)) }
  def traverseIndexed[A, B](xs: Iterable[A])(f: (A, Int) => Wr[B]): Wr[Vector[B]] =
    xs.zipWithIndex.foldLeft(pure(Vector.empty[B])) { case (acc, (a, i)) =>
      acc.flatMap(v => f(a, i).map(b => v :+ b))
    }

/** 診断/結果の JSON 表現（キー順は構造体宣言順、§9.2）。 */
object DiagJson:
  def span(s: Span): ujson.Value =
    ujson.Obj(
      "file" -> s.file,
      "start" -> s.start,
      "end" -> s.end,
      "line" -> s.line,
      "col" -> s.col
    )

  def patch(p: Patch): ujson.Value = p match
    case Patch.Replace(path, t) => ujson.Obj("op" -> "replace", "path" -> path, "template" -> t)
    case Patch.Insert(path, t)  => ujson.Obj("op" -> "insert", "path" -> path, "template" -> t)
    case Patch.Delete(path)     => ujson.Obj("op" -> "delete", "path" -> path)

  def diagnostic(d: Diagnostic): ujson.Value =
    val base = ujson.Obj(
      "kind" -> d.kind.name,
      "severity" -> d.severity.name,
      "span" -> span(d.span),
      "message" -> d.message
    )
    d.data.foreach(v => base("data") = v)
    d.fix.foreach(p => base("fix") = patch(p))
    base

  def diagnostics(ds: Iterable[Diagnostic]): ujson.Value =
    ujson.Arr.from(ds.map(diagnostic))

/** AST パス（§10.2）。 */
object AstPath:
  def apply(base: String, segments: String*): String =
    if segments.isEmpty then base else base + "." + segments.mkString(".")
