package lists.fmt

import lists.ast.*
import lists.diag.{DiagKind, Diagnostic, Span}
import lists.lexer.{Comment, Lexer, Trivia}
import lists.parser.Parser
import lists.util.NumFmt

final case class FormatResult(output: String, diagnostics: Vector[Diagnostic])

/** 唯一の整形形（§10.3）。冪等・AST 保存・トリビア保持。
  *
  * - コメントは直後の要素の前に、その要素と同じ字下げで 1 行ずつ置く（閉じ括弧の直前のコメントは括弧の後ろへ移る）。
  * - トップレベルのフォーム間とコメントの間の空行は、元が 1 行以上なら 1 行に正規化して残す。
  * - 複数行になるリストは要素を 1 行ずつ字下げし、閉じ括弧は最後の要素の行に付ける。
  * - 整形でコメントが 1 つでも失われる場合は整形せず、原文と診断を返す（データを失わない）。 */
object Fmt:
  def formatSource(src: String, file: String): FormatResult =
    val lex = Lexer.tokenize(src, file)
    val (program, diags) = Parser.parseProgram(lex)
    if diags.nonEmpty then FormatResult(src, diags)
    else
      val out = formatProgram(program, Lexer.normalizeSource(src))
      if commentTexts(out, file) == commentTexts(src, file) then FormatResult(out, Vector.empty)
      else
        FormatResult(src, Vector(Diagnostic.error(DiagKind.InternalError, Span(file, 0, 0, 1, 1),
          "整形するとコメントが失われる位置にコメントがあるため、このファイルは整形しません（§10.3 トリビア保持）")))

  private def commentTexts(src: String, file: String): Vector[String] =
    val r = Lexer.tokenize(src, file)
    (r.tokens.flatMap(_.trivia.leading) ++ r.trailing.leading).map(_.text.trim).sorted

  /** 改行数の累積（UTF-8 バイトオフセット → それより前の改行数）。空行の判定に使う。 */
  private final class Lines(text: String):
    private val bytes = text.getBytes(java.nio.charset.StandardCharsets.UTF_8)
    private val acc: Array[Int] = bytes.scanLeft(0)((n, b) => if b == '\n'.toByte then n + 1 else n)
    def newlines(a: Int, b: Int): Int =
      val lo = math.max(0, math.min(a, bytes.length)); val hi = math.max(lo, math.min(b, bytes.length))
      acc(hi) - acc(lo)

  def formatProgram(p: Program, normalizedSrc: String): String =
    val ln = Lines(normalizedSrc)
    val (parts, _) = p.forms.foldLeft((Vector.empty[String], Option.empty[Int])) { case ((acc, prevEnd), f) =>
      val text = topPre(f.trivia, f.span.start, prevEnd, ln) + printTopForm(f)
      (acc :+ text, Some(f.span.end))
    }
    val trailing = p.trailing.leading
    val tail =
      if trailing.isEmpty then ""
      else
        val blank = p.forms.lastOption.exists(f => ln.newlines(f.span.end, trailing.headOption.map(_.span.start).getOrElse(f.span.end)) >= 2)
        "\n" + (if blank then "\n" else "") + commentLines(trailing, ln).mkString("\n")
    (parts.mkString("\n") + tail).stripPrefix("\n") + "\n"

  /** トップレベルの先行コメント（空行つき）。prevEnd は直前フォームの終わり（先頭フォームなら None）。 */
  private def topPre(t: Trivia, formStart: Int, prevEnd: Option[Int], ln: Lines): String =
    val cs = t.leading
    val lines = commentLines(cs, ln)
    val beforeForm = cs.lastOption.exists(c => ln.newlines(c.span.end, formStart) >= 2)
    val blankAtStart = prevEnd.exists(e => ln.newlines(e, cs.headOption.map(_.span.start).getOrElse(formStart)) >= 2)
    val head = if blankAtStart then "\n" else ""
    if cs.isEmpty then head
    else head + lines.mkString("\n") + "\n" + (if beforeForm then "\n" else "")

  /** コメントを 1 行ずつ。コメント同士の間に空行があれば 1 行だけ残す（先頭の空行は呼び出し側で扱う）。 */
  private def commentLines(cs: Vector[Comment], ln: Lines): Vector[String] =
    cs.zipWithIndex.flatMap { case (c, i) =>
      val blank = i > 0 && ln.newlines(cs(i - 1).span.end, c.span.start) >= 2
      (if blank then Vector("") else Vector.empty) :+ c.text.stripTrailing
    }

  /** 要素の前に置くコメント。呼び出し側が要素の 1 行目の字下げを出す前提で、続く行に ind を付ける。 */
  private def pre(t: Trivia, ind: String): String =
    if t.leading.isEmpty then "" else t.leading.map(_.text.stripTrailing).mkString("", "\n" + ind, "\n" + ind)

  def printStringLit(s: String): String =
    val body = s.codePoints.toArray.toVector.map { cp =>
      cp match
        case '"'  => "\\\""
        case '\\' => "\\\\"
        case '\n' => "\\n"
        case '\t' => "\\t"
        case '\r' => "\\r"
        case c if c < 0x20 => "\\u" + Integer.toHexString(0x10000 | c).substring(1)
        case c => new String(Character.toChars(c))
    }
    "\"" + body.mkString + "\""

  private def printLit(v: LitValue): String = v match
    case LitValue.Str(s)  => printStringLit(s)
    case LitValue.Nil     => "nil"
    case LitValue.Bool(b) => b.toString
    case LitValue.Num(n)  => NumFmt.shortest(n)
    case LitValue.Dec(s)  => s + "d"

  private def printParamsList(params: Vector[Param]): String =
    if params.isEmpty then " ()" else " " + params.map(printParam).mkString(" ")

  private val I = "  "

  private def printTopForm(f: TopForm): String = f match
    case TopForm.Import(path, names, _, _) => s"(import ${printStringLit(path)} (${names.mkString(" ")}))"
    case TopForm.Export(names, _, _)       => s"(export ${names.mkString(" ")})"
    case TopForm.TypeDef(name, ty, _, _)   => s"(type $name ${printType(ty)})"
    case TopForm.EffectDef(name, ty, _, _) => s"(effect $name : ${printType(ty)})"
    case TopForm.Defn(effectful, name, params, ret, body, _, _) =>
      val head = s"(defn${if effectful then "!" else ""} $name${printParamsList(params)} : ${printType(ret)}"
      s"$head\n$I${printExpr(body, I)})"
    case TopForm.Prop(name, params, body, _, _) =>
      val quant = "[" + params.map(printParam).mkString(" ") + "]"
      s"(prop ${printStringLit(name)} (forall $quant ${printExpr(body, I)}))"
    case TopForm.Example(actual, expected, _, _) =>
      s"(example ${printExpr(actual, I)}\n$I=> ${printExpr(expected, I)})"
    case TopForm.Error(_, _, _) => ""

  /** 1 行に収まれば (head a b)、どれかが複数行なら要素を 1 行ずつ字下げして並べる。args は ind + I の字下げで印字済み。 */
  private def joinList(head: String, args: Vector[String], ind: String): String =
    if args.isEmpty then s"($head)"
    else if args.forall(a => !a.contains('\n')) then s"($head ${args.mkString(" ")})"
    else s"($head\n${args.map(a => s"$ind$I$a").mkString("\n")})"

  private def printExpr(e: Expr, ind: String): String =
    val in2 = ind + I
    val body = e match
      case Expr.Lit(v, _, _)             => printLit(v)
      case Expr.Sym(name, _, _, _)       => name
      case Expr.FieldAccess(parts, _, _) => parts.mkString(".")
      case Expr.App(name, _, args, _, _) => joinList(name, args.map(printExpr(_, in2)), ind)
      case Expr.Let(binds, body, _, _) =>
        val in3 = in2 + " "
        val bs = binds.map(b => pre(b.trivia, in3) + s"${b.name} ${printExpr(b.expr, in3)}")
        val bv = if bs.forall(!_.contains('\n')) then bs.mkString("[", " ", "]") else bs.mkString("[", "\n" + in3, "]")
        joinList("let", Vector(bv, printExpr(body, in2)), ind)
      case Expr.If(cnd, t, el, _, _) => joinList("if", Vector(printExpr(cnd, in2), printExpr(t, in2), printExpr(el, in2)), ind)
      case Expr.When(cnd, b, _, _)   => joinList("when", Vector(printExpr(cnd, in2), printExpr(b, in2)), ind)
      case Expr.And(l, r, _, _)      => joinList("and", Vector(printExpr(l, in2), printExpr(r, in2)), ind)
      case Expr.Or(l, r, _, _)       => joinList("or", Vector(printExpr(l, in2), printExpr(r, in2)), ind)
      case Expr.Cond(arms, el, _, _) =>
        val in3 = in2 + " "
        val as = arms.map(a => s"$in2${pre(a.trivia, in2)}[${printExpr(a.cond, in3)} ${printExpr(a.body, in3)}]")
        s"(cond\n${as.mkString("\n")}\n$in2[:else ${printExpr(el, in3)}])"
      case Expr.Match(scrut, arms, _, _) =>
        val in3 = in2 + " "
        val as = arms.map(a => s"$in2${pre(a.trivia, in2)}[${printPattern(a.pattern)} ${printExpr(a.body, in3)}]")
        s"(match ${printExpr(scrut, in2)}\n${as.mkString("\n")})"
      case Expr.Do(binds, body, _, _) =>
        val in3 = in2 + " "
        val bs = binds.map(b => s"$in2${pre(b.trivia, in2)}[${b.name} ${printExpr(b.expr, in3)}]")
        s"(do\n${bs.mkString("\n")}\n$in2${printExpr(body, in2)})"
      case Expr.Obj(fields, _, _) =>
        joinList("obj", fields.map(f => pre(f.trivia, in2) + s"(${f.name} ${printExpr(f.expr, in2 + " ")})"), ind)
      case Expr.Fn(params, ret, body, _, _) =>
        joinList(s"fn${printParamsList(params)} : ${printType(ret)}", Vector(printExpr(body, in2)), ind)
      case Expr.Pipe(es, _, _)       => joinList("->", es.map(printExpr(_, in2)), ind)
      case Expr.Error(message, _, _) => s"($message)"
    pre(e.trivia, ind) + body

  private def printParam(p: Param): String = s"(${p.name} : ${printType(p.ty)})"

  private def printType(t: TypeExpr): String = t match
    case TypeExpr.PrimT(name, _, _) =>
      name match
        case Prim.Number => "number"
        case Prim.Dec    => "decimal"
        case Prim.Str    => "string"
        case Prim.Bool   => "bool"
        case Prim.Nil    => "nil"
    case TypeExpr.Alias(name, _, _)    => name
    case TypeExpr.ArrayT(el, _, _)     => s"(Array ${printType(el)})"
    case TypeExpr.UnionT(ms, _, _)     => s"(union ${ms.map(printType).mkString(" ")})"
    case TypeExpr.ObjT(fields, _, _) =>
      val fs = fields.map {
        case TypeField.Field(n, ty, _, _) => s"($n : ${printType(ty)})"
        case TypeField.Tag(n, v, _, _)    => s"($n ${printStringLit(v)})"
      }
      s"(obj ${fs.mkString(" ")})"
    case TypeExpr.ResultT(ok, err, _, _) => s"(Result ${printType(ok)} ${printType(err)})"
    case TypeExpr.FnT(params, ret, _, _) => s"(fn${printParamsList(params)} : ${printType(ret)})"
    case _: TypeExpr.ErrorT              => "_"

  private def printPattern(p: Pat): String = p match
    case _: Pat.Wildcard       => "_"
    case Pat.Var(n, _, _)      => n
    case Pat.Lit(v, _, _)      => printLit(v)
    case Pat.Obj(fs, _, _)     => s"(obj ${fs.map(f => s"(${f.name} ${printPattern(f.pattern)})").mkString(" ")})"
    case Pat.Array(es, _, _)   => s"(Array ${es.map(printPattern).mkString(" ")})"
    case Pat.Or(ps, _, _)      => s"(or ${ps.map(printPattern).mkString(" ")})"
