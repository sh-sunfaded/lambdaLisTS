package lists.fmt

import lists.ast.*
import lists.diag.Diagnostic
import lists.lexer.{Lexer, Trivia}
import lists.parser.Parser
import lists.util.NumFmt

final case class FormatResult(output: String, diagnostics: Vector[Diagnostic])

/** 唯一の整形形（§10.3）。冪等・AST 保存・コメントはトリビアとして先行位置に保持する。 */
object Fmt:
  def formatSource(src: String, file: String): FormatResult =
    val (program, diags) = Parser.parseProgram(Lexer.tokenize(src, file))
    if diags.nonEmpty then FormatResult(src, diags)
    else FormatResult(formatProgram(program), Vector.empty)

  def formatProgram(p: Program): String =
    val parts = p.forms.map(printTopForm(_, "")) ++ p.trailing.leading.map(_.text)
    parts.mkString("\n") + "\n"

  private def comments(t: Trivia, ind: String): String =
    t.leading.map(c => s"$ind${c.text}\n").mkString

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

  private def printTopForm(f: TopForm, ind: String): String = f match
    case TopForm.Import(path, names, tr, _) => s"${comments(tr, ind)}(import ${printStringLit(path)} (${names.mkString(" ")}))"
    case TopForm.Export(names, tr, _)       => s"${comments(tr, ind)}(export ${names.mkString(" ")})"
    case TopForm.TypeDef(name, ty, tr, _)   => s"${comments(tr, ind)}(type $name ${printType(ty)})"
    case TopForm.EffectDef(name, ty, tr, _) => s"${comments(tr, ind)}(effect $name : ${printType(ty)})"
    case TopForm.Defn(effectful, name, params, ret, body, tr, _) =>
      val head = s"${comments(tr, ind)}(defn${if effectful then "!" else ""} $name${printParamsList(params)} : ${printType(ret)}"
      s"$head\n$ind  ${printExpr(body, ind + "  ")})"
    case TopForm.Prop(name, params, body, tr, _) =>
      val quant = "[" + params.map(printParam).mkString(" ") + "]"
      s"${comments(tr, ind)}(prop ${printStringLit(name)} (forall $quant ${printExpr(body, ind + "  ")}))"
    case TopForm.Example(actual, expected, tr, _) =>
      s"${comments(tr, ind)}(example ${printExpr(actual, ind + "  ")}\n$ind  => ${printExpr(expected, ind + "  ")})"
    case TopForm.Error(_, tr, _) => comments(tr, ind)

  private def joinList(head: String, args: Vector[String], ind: String): String =
    if args.forall(a => !a.contains('\n')) then s"($head ${args.mkString(" ")})"
    else s"($head\n${args.map(a => s"$ind  $a").mkString("\n")}\n$ind)"

  private def printExpr(e: Expr, ind: String): String =
    val c = comments(e.trivia, ind)
    val body = e match
      case Expr.Lit(v, _, _)            => printLit(v)
      case Expr.Sym(name, _, _, _)      => name
      case Expr.FieldAccess(parts, _, _) => parts.mkString(".")
      case Expr.App(name, _, args, _, _) => joinList(name, args.map(printExpr(_, ind)), ind)
      case Expr.Let(binds, body, _, _) =>
        val bs = binds.map(b => s"${b.name} ${printExpr(b.expr, ind)}")
        joinList("let", Vector("[" + bs.mkString(" ") + "]", printExpr(body, ind)), ind)
      case Expr.If(cnd, t, el, _, _) => joinList("if", Vector(printExpr(cnd, ind), printExpr(t, ind), printExpr(el, ind)), ind)
      case Expr.When(cnd, b, _, _)   => joinList("when", Vector(printExpr(cnd, ind), printExpr(b, ind)), ind)
      case Expr.And(l, r, _, _)      => joinList("and", Vector(printExpr(l, ind), printExpr(r, ind)), ind)
      case Expr.Or(l, r, _, _)       => joinList("or", Vector(printExpr(l, ind), printExpr(r, ind)), ind)
      case Expr.Cond(arms, el, _, _) =>
        val as = arms.map(a => s"[$ind  ${printExpr(a.cond, ind)} ${printExpr(a.body, ind)}]")
        s"(cond\n${as.mkString("\n")}\n$ind  [:else ${printExpr(el, ind)}]\n$ind)"
      case Expr.Match(scrut, arms, _, _) =>
        val as = arms.map { a =>
          s"${comments(a.trivia, ind + "  ")}$ind  [${printPattern(a.pattern)} ${printExpr(a.body, ind + "    ")}]"
        }
        s"(match ${printExpr(scrut, ind)}\n${as.mkString("\n")}\n$ind)"
      case Expr.Do(binds, body, _, _) =>
        val bs = binds.map(b => s"$ind  [${b.name} ${printExpr(b.expr, ind + "    ")}]")
        s"(do\n${bs.mkString("\n")}\n$ind  ${printExpr(body, ind + "  ")}\n$ind)"
      case Expr.Obj(fields, _, _) =>
        joinList("obj", fields.map(f => s"(${f.name} ${printExpr(f.expr, ind)})"), ind)
      case Expr.Fn(params, ret, body, _, _) =>
        joinList(s"fn${printParamsList(params)} : ${printType(ret)}", Vector(printExpr(body, ind)), ind)
      case Expr.Pipe(es, _, _)      => joinList("->", es.map(printExpr(_, ind)), ind)
      case Expr.Error(message, _, _) => s"($message)"
    c + body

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
