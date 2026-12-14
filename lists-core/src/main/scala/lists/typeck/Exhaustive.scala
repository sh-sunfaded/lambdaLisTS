package lists.typeck

import lists.ast.*
import lists.diag.Span

final case class ExhaustiveResult(missing: Vector[CPat], redundant: Vector[Int])

/** §6.5 網羅性検査。型の「ケース」への分解と、パターンによる被覆判定（Maranget 系の簡略版）。 */
object Exhaustive:
  private enum Case:
    case V(value: Value)
    case T(ty: Type)

  private def litTypeOf(v: Value): Type = v match
    case Value.Nil    => Type.Nil
    case Value.Dec(_) => Type.Dec
    case Value.Str(s) => Type.Lit(s)
    case Value.Num(_) => Type.Num
    case _            => Type.Bool

  private def casesOf(t: Type, s: Subst, aliases: Types.AliasEnv): Vector[Case] =
    Unify.prune(Types.normalizeType(t, aliases), s) match
      case Type.Union(ms) => ms.flatMap(casesOf(_, s, aliases))
      case Type.Bool      => Vector(Case.V(Value.Bool(true)), Case.V(Value.Bool(false)))
      case Type.Nil       => Vector(Case.V(Value.Nil))
      case Type.Lit(v)    => Vector(Case.V(Value.Str(v)))
      case other          => Vector(Case.T(other))

  private def valueEq(a: Value, b: Value): Boolean = (a, b) match
    case (Value.Num(x), Value.Num(y))   => x == y
    case (Value.Dec(x), Value.Dec(y))   => x == y
    case (Value.Str(x), Value.Str(y))   => x == y
    case (Value.Bool(x), Value.Bool(y)) => x == y
    case (Value.Nil, Value.Nil)         => true
    case _                              => false

  private def covers(p: CPat, c: Case, s: Subst, aliases: Types.AliasEnv): Boolean = p match
    case _: CPat.Wildcard | _: CPat.Var => true
    case CPat.Lit(v, _) =>
      c match
        case Case.V(cv) => valueEq(v, cv)
        case Case.T(t) =>
          val ct = Unify.prune(Types.normalizeType(t, aliases), s)
          v match
            case Value.Nil    => ct == Type.Nil
            case Value.Str(x) => ct match
              case Type.Lit(l) => l == x
              case _           => false
            case _ => false
    case CPat.Or(ps, _) => ps.exists(covers(_, c, s, aliases))
    case CPat.Obj(fields, _) =>
      c match
        case Case.T(t) =>
          Unify.prune(Types.normalizeType(t, aliases), s) match
            case Type.Obj(tf) =>
              fields.forall { case (n, sub) => tf.get(n).exists(ft => covers(sub, Case.T(ft), s, aliases)) }
            case _ => false
        case _ => false
    case _: CPat.Arr => false

  private def caseToPattern(c: Case): CPat = c match
    case Case.V(v) => CPat.Lit(v, Span.empty)
    case Case.T(t) =>
      t match
        case Type.Lit(v)    => CPat.Lit(Value.Str(v), Span.empty)
        case Type.Obj(fs)   => CPat.Obj(fs.toVector.map((n, ft) => (n, caseToPattern(Case.T(ft)))), Span.empty)
        case Type.Union(ms) => CPat.Or(ms.map(m => caseToPattern(Case.T(m))), Span.empty)
        case _              => CPat.Wildcard(Span.empty)

  def patternEqual(a: CPat, b: CPat): Boolean = (a, b) match
    case (_: CPat.Wildcard, _: CPat.Wildcard) => true
    case (CPat.Var(x, _), CPat.Var(y, _))     => x == y
    case (CPat.Lit(x, _), CPat.Lit(y, _))     => valueEq(x, y)
    case (CPat.Obj(xs, _), CPat.Obj(ys, _)) =>
      xs.length == ys.length && xs.zip(ys).forall { case ((n, x), (m, y)) => n == m && patternEqual(x, y) }
    case (CPat.Arr(xs, _), CPat.Arr(ys, _)) => xs.length == ys.length && xs.zip(ys).forall((x, y) => patternEqual(x, y))
    case (CPat.Or(xs, _), CPat.Or(ys, _))   => xs.length == ys.length && xs.zip(ys).forall((x, y) => patternEqual(x, y))
    case _                                  => false

  private def patternsEqual(a: Vector[CPat], b: Vector[CPat]): Boolean =
    a.length == b.length && a.zip(b).forall((x, y) => patternEqual(x, y))

  private def missingCases(t: Type, arms: Vector[CPat], s: Subst, aliases: Types.AliasEnv): Vector[CPat] =
    casesOf(t, s, aliases).foldLeft(Vector.empty[CPat]) { (out, c) =>
      if arms.exists(covers(_, c, s, aliases)) then out
      else
        val p = caseToPattern(c)
        if out.exists(patternEqual(_, p)) then out else out :+ p
    }

  def checkExhaustive(scrutinee: Type, arms: Vector[CPat], s: Subst, aliases: Types.AliasEnv): ExhaustiveResult =
    val missing = missingCases(scrutinee, arms, s, aliases)
    val redundant = (1 until arms.length).toVector.filter { i =>
      patternsEqual(missingCases(scrutinee, arms.take(i), s, aliases), missingCases(scrutinee, arms.take(i + 1), s, aliases))
    }
    ExhaustiveResult(missing, redundant)

  /** 診断メッセージ用のパターン印字。 */
  def printPattern(p: CPat): String = p match
    case _: CPat.Wildcard => "_"
    case CPat.Var(n, _)   => n
    case CPat.Lit(v, _) =>
      v match
        case Value.Nil    => "nil"
        case Value.Str(s) => Types.jsonString(s)
        case Value.Num(n) => lists.util.NumFmt.shortest(n)
        case Value.Bool(b) => b.toString
        case _            => "nil"
    case CPat.Obj(fs, _) => s"(obj ${fs.map((n, sub) => s"($n ${printPattern(sub)})").mkString(" ")})"
    case CPat.Arr(es, _) => s"(Array ${es.map(printPattern).mkString(" ")})"
    case CPat.Or(ps, _)  => s"(or ${ps.map(printPattern).mkString(" ")})"
