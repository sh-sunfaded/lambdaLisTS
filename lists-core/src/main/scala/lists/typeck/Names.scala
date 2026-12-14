package lists.typeck

import lists.ast.*
import lists.desugar.Desugar
import lists.diag.*

/** §2.3 命名規約（name-convention）検査。パーサ回復とは独立に AST を走査する。 */
object Names:
  private def isUpper(c: Char): Boolean = c >= 'A' && c <= 'Z'
  private def isLower(c: Char): Boolean = c >= 'a' && c <= 'z'

  def valueNameViolation(name: String): Boolean =
    if name == "_" then false else name.exists(isUpper) || name.contains('_')

  def typeNameViolation(name: String): Boolean =
    if name == "_" then false
    else if name.contains('_') then true
    else name.headOption.exists(isLower) && name.exists(isUpper)

  def toKebab(name: String): String =
    name.zipWithIndex.foldLeft("") { case (out, (c, i)) =>
      if c == '_' then (if out.nonEmpty && !out.endsWith("-") then out + "-" else out)
      else if isUpper(c) then
        val sep = if i > 0 && out.nonEmpty && !out.endsWith("-") then "-" else ""
        out + sep + c.toLower.toString
      else out + c.toString
    }

  private def report(name: String, span: Span, path: String, valueNs: Boolean): Vector[Diagnostic] =
    val violation = if valueNs then valueNameViolation(name) else typeNameViolation(name)
    if !violation then Vector.empty
    else
      val kebab = toKebab(name)
      val ns = if valueNs then "値" else "型"
      Vector(
        Diagnostic(
          DiagKind.NameConvention,
          Severity.Error,
          span,
          s"${ns}名前空間のシンボル名 '$name' は kebab-case ではありません（§2.3）。修正候補: '$kebab'",
          Some(ujson.Obj("path" -> path)),
          Some(Patch.Replace(path, kebab))
        )
      )

  private def p(base: String, segs: String*): String = AstPath(base, segs*)

  def check(program: Program, typeAliases: Set[String]): Vector[Diagnostic] =
    val indexed = program.forms.foldLeft((Vector.empty[(TopForm, Int)], 0)) { case ((acc, e), f) =>
      f match
        case _: TopForm.Example => (acc :+ (f -> e), e + 1)
        case _                  => (acc :+ (f -> 0), e)
    }._1
    indexed.flatMap { case (f, i) => top(f, i, typeAliases) }

  private def top(form: TopForm, index: Int, typeAliases: Set[String]): Vector[Diagnostic] =
    val base = Desugar.topFormPath(form, index)
    form match
      case TopForm.Import(_, names, _, span) => names.zipWithIndex.flatMap(impName(_, _, span, base, typeAliases))
      case TopForm.Export(names, _, span)    => names.zipWithIndex.flatMap(impName(_, _, span, base, typeAliases))
      case TopForm.TypeDef(name, ty, _, span) => report(name, span, base, false) ++ typ(ty, p(base, "type"))
      case TopForm.EffectDef(name, ty, _, span) => report(name, span, base, true) ++ typ(ty, p(base, "type"))
      case TopForm.Defn(_, name, params, ret, body, _, span) =>
        report(name, span, base, true) ++
          params.zipWithIndex.flatMap((pa, i) => param(pa, p(base, "params", i.toString))) ++
          typ(ret, p(base, "ret")) ++ expr(body, p(base, "body"))
      case TopForm.Prop(_, params, body, _, _) =>
        params.zipWithIndex.flatMap((pa, i) => param(pa, p(base, "params", i.toString))) ++ expr(body, p(base, "body"))
      case TopForm.Example(a, e, _, _) => expr(a, p(base, "args", "0")) ++ expr(e, p(base, "args", "2"))
      case _: TopForm.Error => Vector.empty

  private def impName(n: String, i: Int, span: Span, base: String, typeAliases: Set[String]): Vector[Diagnostic] =
    val valueNs = !typeAliases.contains(n) && !n.exists(isUpper)
    report(n, span, p(base, "names", i.toString), valueNs)

  private def param(pa: Param, path: String): Vector[Diagnostic] =
    report(pa.name, pa.span, path, true) ++ typ(pa.ty, p(path, "type"))

  private def expr(e: Expr, path: String): Vector[Diagnostic] = e match
    case _: Expr.Lit | _: Expr.Sym | _: Expr.Error => Vector.empty
    case Expr.App(_, _, args, _, _) => args.zipWithIndex.flatMap((a, i) => expr(a, p(path, "args", i.toString)))
    case Expr.Pipe(args, _, _) => args.zipWithIndex.flatMap((a, i) => expr(a, p(path, "args", i.toString)))
    case Expr.FieldAccess(parts, _, span) => parts.zipWithIndex.flatMap((n, i) => report(n, span, p(path, "parts", i.toString), true))
    case Expr.Let(binds, body, _, _) =>
      binds.zipWithIndex.flatMap { (b, i) =>
        val bp = p(path, "binds", i.toString)
        report(b.name, b.span, bp, true) ++ expr(b.expr, p(bp, "expr"))
      } ++ expr(body, p(path, "body"))
    case Expr.Do(binds, body, _, _) =>
      binds.zipWithIndex.flatMap { (b, i) =>
        val bp = p(path, "binds", i.toString)
        report(b.name, b.span, bp, true) ++ expr(b.expr, p(bp, "expr"))
      } ++ expr(body, p(path, "body"))
    case Expr.If(c, t, el, _, _) => expr(c, p(path, "cond")) ++ expr(t, p(path, "then")) ++ expr(el, p(path, "else"))
    case Expr.When(c, b, _, _) => expr(c, p(path, "cond")) ++ expr(b, p(path, "body"))
    case Expr.Cond(arms, el, _, _) =>
      arms.zipWithIndex.flatMap { (a, i) =>
        val ap = p(path, "arms", i.toString)
        expr(a.cond, p(ap, "cond")) ++ expr(a.body, p(ap, "body"))
      } ++ expr(el, p(path, "else"))
    case Expr.And(l, r, _, _) => expr(l, p(path, "left")) ++ expr(r, p(path, "right"))
    case Expr.Or(l, r, _, _)  => expr(l, p(path, "left")) ++ expr(r, p(path, "right"))
    case Expr.Match(s, arms, _, _) =>
      expr(s, p(path, "scrutinee")) ++ arms.zipWithIndex.flatMap { (a, i) =>
        val ap = p(path, "arms", i.toString)
        pat(a.pattern, p(ap, "pattern")) ++ expr(a.body, p(ap, "body"))
      }
    case Expr.Obj(fields, _, _) =>
      fields.zipWithIndex.flatMap { (f, i) =>
        val fp = p(path, "fields", i.toString)
        report(f.name, f.span, fp, true) ++ expr(f.expr, p(fp, "expr"))
      }
    case Expr.Fn(params, ret, body, _, _) =>
      params.zipWithIndex.flatMap((pa, i) => param(pa, p(path, "params", i.toString))) ++
        typ(ret, p(path, "ret")) ++ expr(body, p(path, "body"))

  private def pat(pt: Pat, path: String): Vector[Diagnostic] = pt match
    case _: Pat.Wildcard | _: Pat.Lit => Vector.empty
    case Pat.Var(name, _, span) => report(name, span, path, true)
    case Pat.Obj(fields, _, _) =>
      fields.zipWithIndex.flatMap { (f, i) =>
        val fp = p(path, "fields", i.toString)
        report(f.name, f.span, fp, true) ++ pat(f.pattern, p(fp, "pattern"))
      }
    case Pat.Array(els, _, _) => els.zipWithIndex.flatMap((e, i) => pat(e, p(path, "elements", i.toString)))
    case Pat.Or(ps, _, _)     => ps.zipWithIndex.flatMap((x, i) => pat(x, p(path, "patterns", i.toString)))

  private def typ(t: TypeExpr, path: String): Vector[Diagnostic] = t match
    case _: TypeExpr.PrimT | _: TypeExpr.ErrorT => Vector.empty
    case TypeExpr.Alias(name, _, span) => report(name, span, path, false)
    case TypeExpr.ArrayT(el, _, _) => typ(el, p(path, "element"))
    case TypeExpr.UnionT(ms, _, _) => ms.zipWithIndex.flatMap((m, i) => typ(m, p(path, "members", i.toString)))
    case TypeExpr.ObjT(fields, _, _) =>
      fields.zipWithIndex.flatMap { (f, i) =>
        val fp = p(path, "fields", i.toString)
        f match
          case TypeField.Field(name, ty, _, span) => report(name, span, fp, true) ++ typ(ty, p(fp, "type"))
          case TypeField.Tag(name, _, _, span)    => report(name, span, fp, true)
      }
    case TypeExpr.ResultT(ok, err, _, _) => typ(ok, p(path, "ok")) ++ typ(err, p(path, "err"))
    case TypeExpr.FnT(params, ret, _, _) =>
      params.zipWithIndex.flatMap((pa, i) => param(pa, p(path, "params", i.toString))) ++ typ(ret, p(path, "ret"))
