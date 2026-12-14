package lists.typeck

import lists.ast.*
import scala.annotation.tailrec

/** 型変数の代入（インデックス = 変数 id）。 */
type Subst = Vector[Option[Type]]

/** §6.4 単一化。純粋関数: 成功時は新しい代入を返し、失敗時は None（代入は呼び出し側で保持）。 */
object Unify:
  @tailrec
  def prune(t: Type, s: Subst): Type = t match
    case Type.Var(id) =>
      s.lift(id).flatten match
        case Some(next) => prune(next, s)
        case None       => t
    case _ => t

  def occurs(id: Int, t: Type, s: Subst): Boolean = prune(t, s) match
    case Type.Var(v)      => v == id
    case Type.Arr(e)      => occurs(id, e, s)
    case Type.Union(ms)   => ms.exists(occurs(id, _, s))
    case Type.Obj(fs)     => fs.valuesIterator.exists(occurs(id, _, s))
    case Type.Res(o, e)   => occurs(id, o, s) || occurs(id, e, s)
    case Type.Fn(ps, r)   => ps.exists(occurs(id, _, s)) || occurs(id, r, s)
    case _                => false

  def applySubst(t: Type, s: Subst): Type = prune(t, s) match
    case v: Type.Var     => v
    case Type.Arr(e)     => Type.Arr(applySubst(e, s))
    case Type.Union(ms)  => Type.Union(ms.map(applySubst(_, s)))
    case Type.Obj(fs)    => Type.Obj(fs.map { case (k, v) => (k, applySubst(v, s)) })
    case Type.Res(o, e)  => Type.Res(applySubst(o, s), applySubst(e, s))
    case Type.Fn(ps, r)  => Type.Fn(ps.map(applySubst(_, s)), applySubst(r, s))
    case other           => other

  private def setVar(s: Subst, id: Int, t: Type): Subst =
    val grown = if s.length <= id then s ++ Vector.fill(id + 1 - s.length)(Option.empty[Type]) else s
    grown.updated(id, Some(t))

  /** 失敗時に代入を巻き戻す単一化（成功なら新代入、失敗なら元の代入を返す）。 */
  def tryUnify(a: Type, b: Type, s: Subst, aliases: Types.AliasEnv): (Boolean, Subst) =
    unify(a, b, s, aliases) match
      case Some((_, s2)) => (true, s2)
      case None          => (false, s)

  def unify(a0: Type, b0: Type, s0: Subst, aliases: Types.AliasEnv): Option[(Type, Subst)] =
    val a1 = prune(a0, s0)
    val b1 = prune(b0, s0)
    val a = a1 match
      case _: Type.Alias => prune(Types.normalizeType(a1, aliases), s0)
      case _             => a1
    val b = b1 match
      case _: Type.Alias => prune(Types.normalizeType(b1, aliases), s0)
      case _             => b1
    (a, b) match
      case (Type.Var(id), Type.Var(bid)) if id == bid => Some((a, s0))
      case (Type.Var(id), _) =>
        if occurs(id, b, s0) then None else Some((b, setVar(s0, id, b)))
      case (_, Type.Var(id)) =>
        if occurs(id, a, s0) then None else Some((a, setVar(s0, id, a)))
      case (Type.Union(ams), Type.Union(bms)) =>
        val res = ams.foldLeft(Option(s0)) { (acc, ma) =>
          acc.flatMap { s =>
            bms.iterator.map(mb => tryUnify(ma, mb, s, aliases)).collectFirst { case (true, s2) => s2 }
          }
        }
        res.map(s => (a, s))
      case (Type.Union(ams), _) =>
        ams.iterator.map(ma => tryUnify(ma, b, s0, aliases)).collectFirst { case (true, s2) => (a, s2) }
      case (_, Type.Union(bms)) =>
        bms.iterator.map(mb => tryUnify(a, mb, s0, aliases)).collectFirst { case (true, s2) => (a, s2) }
      case (Type.Num, Type.Num) | (Type.Dec, Type.Dec) | (Type.Str, Type.Str) | (Type.Bool, Type.Bool) | (Type.Nil, Type.Nil) =>
        Some((a, s0))
      case (Type.Lit(x), Type.Lit(y)) => if x == y then Some((a, s0)) else None
      case (Type.Lit(_), Type.Str) | (Type.Str, Type.Lit(_)) => Some((a, s0))
      case (Type.Arr(x), Type.Arr(y)) => unify(x, y, s0, aliases)
      case (Type.Obj(fa), Type.Obj(fb)) =>
        fb.foldLeft(Option(s0)) { case (acc, (k, bv)) =>
          acc.flatMap(s => fa.get(k).flatMap(av => unify(av, bv, s, aliases).map(_._2)))
        }.map(s => (a, s))
      case (Type.Res(x1, x2), Type.Res(y1, y2)) =>
        for
          (_, s1) <- unify(x1, y1, s0, aliases)
          (_, s2) <- unify(x2, y2, s1, aliases)
        yield (a, s2)
      case (Type.Fn(xs, xr), Type.Fn(ys, yr)) =>
        if xs.length != ys.length then None
        else
          val ps = xs.zip(ys).foldLeft(Option(s0)) { case (acc, (x, y)) => acc.flatMap(s => unify(x, y, s, aliases).map(_._2)) }
          ps.flatMap(s => unify(xr, yr, s, aliases)).map((_, s) => (a, s))
      case _ => None
