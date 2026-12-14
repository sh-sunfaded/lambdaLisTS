package lists.desugar

import lists.ast.*
import lists.diag.*
import lists.util.Decimal

/** 脱糖 §4-5: 構文木 → Core IR。fresh 名カウンタと診断を状態として持つ純粋な State/Writer。 */
final case class Ds[+A](run: Int => (A, Int, Vector[Diagnostic])):
  def map[B](f: A => B): Ds[B] = Ds { n =>
    val (a, n1, d) = run(n)
    (f(a), n1, d)
  }
  def flatMap[B](f: A => Ds[B]): Ds[B] = Ds { n =>
    val (a, n1, d1) = run(n)
    val (b, n2, d2) = f(a).run(n1)
    (b, n2, d1 ++ d2)
  }
  def withFilter(p: A => Boolean): Ds[A] = this

object Ds:
  def pure[A](a: A): Ds[A] = Ds(n => (a, n, Vector.empty))
  def error(d: Diagnostic): Ds[Unit] = Ds(n => ((), n, Vector(d)))
  def fresh(base: String): Ds[String] = Ds(n => ((if n == 0 then base else base + n.toString), n + 1, Vector.empty))
  def traverse[A, B](xs: Iterable[A])(f: A => Ds[B]): Ds[Vector[B]] =
    xs.foldLeft(pure(Vector.empty[B]))((acc, a) => acc.flatMap(v => f(a).map(b => v :+ b)))
  def traverseIdx[A, B](xs: Iterable[A])(f: (A, Int) => Ds[B]): Ds[Vector[B]] =
    xs.zipWithIndex.foldLeft(pure(Vector.empty[B])) { case (acc, (a, i)) => acc.flatMap(v => f(a, i).map(b => v :+ b)) }

final case class DesugarResult(defs: Vector[CoreDef], diagnostics: Vector[Diagnostic])

object Desugar:
  def desugar(program: Program): DesugarResult =
    val (defs, _, diags) = runProgram(program).run(0)
    DesugarResult(defs, diags)

  def desugarExpr(e: Expr): Core =
    expr(e, "(expr)", "").run(0)._1

  def topFormPath(form: TopForm, index: Int): String = form match
    case f: TopForm.Defn     => s"(defn ${f.name})"
    case f: TopForm.TypeDef  => s"(type ${f.name})"
    case f: TopForm.EffectDef => s"(effect ${f.name})"
    case _: TopForm.Prop     => s"(prop $index)"
    case _: TopForm.Example  => s"(example $index)"
    case _: TopForm.Import   => "(import)"
    case _: TopForm.Export   => "(export)"
    case _: TopForm.Error    => "(error)"

  private def runProgram(program: Program): Ds[Vector[CoreDef]] =
    val indexed = program.forms.foldLeft((Vector.empty[(TopForm, Int)], 0, 0)) { case ((acc, p, e), f) =>
      f match
        case _: TopForm.Prop    => (acc :+ (f -> p), p + 1, e)
        case _: TopForm.Example => (acc :+ (f -> e), p, e + 1)
        case _                  => (acc :+ (f -> 0), p, e)
    }._1
    Ds.traverse(indexed) { case (f, i) => topForm(f, topFormPath(f, i)) }

  private def litValue(v: LitValue): Value = v match
    case LitValue.Num(n)  => Value.Num(n)
    case LitValue.Dec(t)  => Value.Dec(Decimal.parse(t).getOrElse(BigInt(0)))
    case LitValue.Str(s)  => Value.Str(s)
    case LitValue.Bool(b) => Value.Bool(b)
    case LitValue.Nil     => Value.Nil

  private def err(span: Span, message: String, path: String): Ds[Unit] =
    Ds.error(Diagnostic.errorData(DiagKind.ParseError, span, message, ujson.Obj("path" -> path)))

  private def p(base: String, segs: String*): String = AstPath(base, segs*)

  private def topForm(form: TopForm, path: String): Ds[CoreDef] = form match
    case TopForm.Import(pth, names, _, span) => Ds.pure(CoreDef.Import(pth, names, span))
    case TopForm.Export(names, _, span)      => Ds.pure(CoreDef.Export(names, span))
    case TopForm.TypeDef(name, ty, _, span) =>
      typ(ty, p(path, "type")).map(t => CoreDef.TypeD(name, t, span, path))
    case TopForm.EffectDef(name, ty, _, span) =>
      typ(ty, p(path, "type")).map(t => CoreDef.EffectD(name, t, span, path))
    case TopForm.Defn(effectful, name, params, ret, body, _, span) =>
      for
        ps <- Ds.traverseIdx(params)((pa, i) => param(pa, p(path, "params", i.toString)))
        r <- typ(ret, p(path, "ret"))
        host = if effectful then params.headOption.map(_.name).getOrElse("") else ""
        b <- expr(body, p(path, "body"), host)
      yield CoreDef.Defn(name, ps, r, b, !effectful, span, path)
    case TopForm.Prop(name, params, body, _, span) =>
      for
        ps <- Ds.traverseIdx(params)((pa, i) => param(pa, p(path, "params", i.toString)))
        b <- expr(body, p(path, "body"), "")
      yield CoreDef.Prop(name, ps, b, span, path)
    case TopForm.Example(actual, expected, _, span) =>
      for
        a <- expr(actual, p(path, "args", "0"), "")
        e <- expr(expected, p(path, "args", "2"), "")
      yield CoreDef.Example(a, e, span, path)
    case TopForm.Error(message, _, span) =>
      err(span, message, path).map(_ => CoreDef.Error(message, span, path))

  private def param(pa: Param, path: String): Ds[CParam] =
    typ(pa.ty, p(path, "type")).map(t => CParam(pa.name, t))

  private def typ(t: TypeExpr, path: String): Ds[Type] = t match
    case TypeExpr.PrimT(name, _, _) =>
      Ds.pure(name match
        case Prim.Number => Type.Num
        case Prim.Dec    => Type.Dec
        case Prim.Str    => Type.Str
        case Prim.Bool   => Type.Bool
        case Prim.Nil    => Type.Nil)
    case TypeExpr.Alias(name, _, _) => Ds.pure(Type.Alias(name))
    case TypeExpr.ArrayT(el, _, _) => typ(el, p(path, "element")).map(Type.Arr(_))
    case TypeExpr.UnionT(ms, _, _) =>
      Ds.traverseIdx(ms)((m, i) => typ(m, p(path, "members", i.toString))).map(Type.Union(_))
    case TypeExpr.ObjT(fields, _, _) =>
      Ds.traverseIdx(fields) { (f, i) =>
        f match
          case TypeField.Field(name, ty, _, _) =>
            typ(ty, p(path, "fields", i.toString, "type")).map(t2 => (name, t2))
          case TypeField.Tag(name, value, _, _) => Ds.pure((name, Type.Lit(value): Type))
      }.map(fs => Type.Obj(Keys.mapOf(fs)))
    case TypeExpr.ResultT(ok, e, _, _) =>
      for
        o <- typ(ok, p(path, "ok"))
        e2 <- typ(e, p(path, "err"))
      yield Type.Res(o, e2)
    case TypeExpr.FnT(params, ret, _, _) =>
      for
        ps <- Ds.traverseIdx(params)((pa, i) => typ(pa.ty, p(path, "params", i.toString, "type")))
        r <- typ(ret, p(path, "ret"))
      yield Type.Fn(ps, r)
    case TypeExpr.ErrorT(message, _, span) =>
      err(span, message, path).map(_ => Type.Alias("<parse-error>"))

  private def effectName(name: String): String = name.reverse.dropWhile(_ == '!').reverse

  private def expr(e: Expr, path: String, host: String): Ds[Core] =
    def ex(x: Expr, pth: String): Ds[Core] = expr(x, pth, host)
    e match
      case Expr.Lit(v, _, span) => Ds.pure(Core.Lit(litValue(v), span))
      case Expr.Sym(name, effect, _, span) =>
        if effect then Ds.pure(Core.EffectCall(host, effectName(name), Vector.empty, span))
        else Ds.pure(Core.Var(name, span))
      case Expr.FieldAccess(parts, _, span) =>
        val first: Core = Core.Var(parts.headOption.getOrElse(""), span)
        Ds.pure(parts.drop(1).foldLeft(first)((acc, n) => Core.Field(acc, n, span)))
      case Expr.App(name, effect, args, _, span) =>
        Ds.traverseIdx(args)((a, i) => ex(a, p(path, "args", i.toString))).map { as =>
          if effect then Core.EffectCall(host, effectName(name), as, span)
          else Core.App(Core.Var(name, span), as, span)
        }
      case Expr.Let(binds, body, _, span) =>
        for
          b <- ex(body, p(path, "body"))
          rhss <- Ds.traverseIdx(binds.zipWithIndex.reverse) { case ((bd, i), _) => ex(bd.expr, p(path, "binds", i.toString)).map(r => (bd.name, r)) }
        yield rhss.foldLeft(b)((acc, nr) => Core.Let(nr._1, nr._2, acc, span))
      case Expr.If(c, t, el, _, span) =>
        for
          c1 <- ex(c, p(path, "cond"))
          t1 <- ex(t, p(path, "then"))
          e1 <- ex(el, p(path, "else"))
        yield Core.If(c1, t1, e1, span)
      case Expr.When(c, body, _, span) =>
        for
          c1 <- ex(c, p(path, "cond"))
          b1 <- ex(body, p(path, "body"))
        yield Core.If(c1, b1, Core.Lit(Value.Nil, span), span)
      case Expr.Cond(arms, elseE, _, span) =>
        for
          el <- ex(elseE, p(path, "arms", arms.length.toString))
          rs <- Ds.traverse(arms.zipWithIndex.reverse) { case (arm, i) =>
            for
              c <- ex(arm.cond, p(path, "arms", i.toString))
              b <- ex(arm.body, p(path, "arms", i.toString))
            yield (c, b)
          }
        yield rs.foldLeft(el)((acc, cb) => Core.If(cb._1, cb._2, acc, span))
      case Expr.And(l, r, _, span) =>
        for
          l1 <- ex(l, p(path, "args", "0"))
          r1 <- ex(r, p(path, "args", "1"))
        yield Core.If(l1, r1, Core.Lit(Value.Bool(false), span), span)
      case Expr.Or(l, r, _, span) =>
        for
          t <- Ds.fresh("$t")
          l1 <- ex(l, p(path, "args", "0"))
          r1 <- ex(r, p(path, "args", "1"))
        yield Core.Let(t, l1, Core.If(Core.Var(t, span), Core.Lit(Value.Bool(true), span), r1, span), span)
      case Expr.Match(s, arms, _, span) =>
        for
          s1 <- ex(s, p(path, "scrutinee"))
          as <- Ds.traverseIdx(arms)((a, i) => ex(a.body, p(path, "arms", i.toString)).map(b => CArm(pattern(a.pattern), b)))
        yield Core.Match(s1, as, span)
      case Expr.Do(binds, body, _, span) =>
        for
          bs <- Ds.traverseIdx(binds)((b, i) => ex(b.expr, p(path, "binds", i.toString)).map(x => CDoBind(b.name, x)))
          b1 <- ex(body, p(path, "body"))
        yield Core.Do(bs, b1, span)
      case Expr.Obj(fields, _, span) =>
        Ds.traverseIdx(fields)((f, i) => ex(f.expr, p(path, "fields", i.toString)).map(x => (f.name, x))).map(Core.Obj(_, span))
      case Expr.Fn(params, ret, body, _, span) =>
        for
          ps <- Ds.traverseIdx(params)((pa, i) => param(pa, p(path, "params", i.toString)))
          r <- typ(ret, p(path, "ret"))
          b <- ex(body, p(path, "body"))
        yield Core.Lam(ps, r, b, true, span)
      case Expr.Pipe(exprs, _, span) =>
        Ds.traverseIdx(exprs)((x, i) => ex(x, p(path, "args", i.toString))).map { cs =>
          cs.drop(1).foldLeft(cs.headOption.getOrElse(Core.Error("empty pipe", span)))((acc, f) => Core.App(f, Vector(acc), span))
        }
      case Expr.Error(message, _, span) =>
        err(span, message, path).map(_ => Core.Error(message, span))

  private def pattern(pt: Pat): CPat = pt match
    case Pat.Wildcard(_, span) => CPat.Wildcard(span)
    case Pat.Var(name, _, span) => CPat.Var(name, span)
    case Pat.Lit(v, _, span) => CPat.Lit(litValue(v), span)
    case Pat.Obj(fields, _, span) => CPat.Obj(fields.map(f => (f.name, pattern(f.pattern))), span)
    case Pat.Array(els, _, span) => CPat.Arr(els.map(pattern), span)
    case Pat.Or(ps, _, span) => CPat.Or(ps.map(pattern), span)
