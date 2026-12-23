package lists.typeck

import lists.ast.*
import lists.diag.Span

final case class ExhaustiveResult(missing: Vector[CPat], redundant: Vector[Int])

/** §6.5 網羅性・冗長性検査。Maranget のパターン行列による有用性判定（"Warnings for pattern matching", 2007）。
  *
  * 型ごとのコンストラクタ:
  * - bool は true/false、nil は nil、文字列リテラル型はその文字列、obj はフィールド列を引数に持つ 1 コンストラクタ（いずれも有限）
  * - union は各メンバーのコンストラクタの和（メンバーがすべて有限のときだけ完全）
  * - 配列は長さごとのコンストラクタ（無限）、number/decimal/string はリテラルごとのコンストラクタ（無限）
  * - Result・関数・型変数は分解できない（変数・ワイルドカードでのみ網羅できる）
  */
object Exhaustive:
  private enum Ctor:
    case BoolC(b: Boolean)
    case NilC
    case StrC(s: String)
    case NumC(n: Double)
    case DecC(d: BigInt)
    case ObjC(member: Int)
    case ArrC(member: Int, len: Int)

  import Ctor.*

  private type Row = Vector[CPat]

  private def wild: CPat = CPat.Wildcard(Span.empty)

  private final class Ctx(s: Subst, aliases: Types.AliasEnv):
    def norm(t: Type): Type = Unify.prune(Types.normalizeType(t, aliases), s)

    /** union を平らにしたメンバー（union でなければ自身 1 つ）。 */
    def members(t: Type): Vector[Type] = norm(t) match
      case Type.Union(ms) => ms.flatMap(members)
      case other          => Vector(other)

    def objFields(t: Type): Vector[(String, Type)] = norm(t) match
      case Type.Obj(fs) => fs.toVector
      case _            => Vector.empty

    private def memberCtors(m: Type, i: Int): Option[Vector[Ctor]] = m match
      case Type.Bool   => Some(Vector(BoolC(true), BoolC(false)))
      case Type.Nil    => Some(Vector(NilC))
      case Type.Lit(v) => Some(Vector(StrC(v)))
      case Type.Obj(_) => Some(Vector(ObjC(i)))
      case _           => None

    /** 型のコンストラクタが有限ならその全体。無限なメンバーがあれば None。 */
    def finiteCtors(t: Type): Option[Vector[Ctor]] =
      val parts = members(t).zipWithIndex.map { case (m, i) => memberCtors(m, i) }
      if parts.nonEmpty && parts.forall(_.isDefined) then Some(parts.flatten.flatten.distinct) else None

    /** 有限なメンバーのコンストラクタだけ（不足パターンの候補を先に試すため）。 */
    def someFiniteCtors(t: Type): Vector[Ctor] =
      members(t).zipWithIndex.flatMap { case (m, i) => memberCtors(m, i).getOrElse(Vector.empty) }.distinct

    def arrMember(t: Type): Option[Int] =
      members(t).zipWithIndex.collectFirst { case (Type.Arr(_), i) => i }

    /** パターン先頭のコンストラクタ（ワイルドカード・変数は空、obj はフィールドが揃うメンバーすべて）。 */
    def headCtors(p: CPat, t: Type): Vector[Ctor] = p match
      case CPat.Lit(v, _) =>
        v match
          case Value.Bool(b) => Vector(BoolC(b))
          case Value.Nil     => Vector(NilC)
          case Value.Str(x)  => Vector(StrC(x))
          case Value.Num(n)  => Vector(NumC(n))
          case Value.Dec(d)  => Vector(DecC(d))
          case _             => Vector.empty
      case CPat.Obj(fields, _) =>
        members(t).zipWithIndex.collect {
          case (Type.Obj(fs), i) if fields.forall { case (n, _) => fs.contains(n) } => ObjC(i)
        }
      case CPat.Arr(els, _) => arrMember(t).map(i => ArrC(i, els.length)).toVector
      case _                => Vector.empty

    def argTypes(c: Ctor, t: Type): Vector[Type] = c match
      case ObjC(i)    => members(t).lift(i).map(objFields).getOrElse(Vector.empty).map(_._2)
      case ArrC(i, k) => Vector.fill(k)(members(t).lift(i).collect { case Type.Arr(e) => e }.getOrElse(Type.Nil))
      case _          => Vector.empty

    /** c で特殊化したときの先頭要素の部分パターン。c に当たらなければ None。 */
    def subPatterns(c: Ctor, p: CPat, t: Type): Option[Vector[CPat]] =
      p match
        case _: CPat.Wildcard | _: CPat.Var => Some(Vector.fill(argTypes(c, t).length)(wild))
        case _ if !headCtors(p, t).contains(c) => None
        case CPat.Obj(fields, _) =>
          c match
            case ObjC(i) =>
              val keys = members(t).lift(i).map(objFields).getOrElse(Vector.empty).map(_._1)
              Some(keys.map(k => fields.collectFirst { case (n, sub) if n == k => sub }.getOrElse(wild)))
            case _ => None
        case CPat.Arr(els, _) => Some(els)
        case _                => Some(Vector.empty)

    def toPattern(c: Ctor, args: Vector[CPat], t: Type): CPat = c match
      case BoolC(b) => CPat.Lit(Value.Bool(b), Span.empty)
      case NilC     => CPat.Lit(Value.Nil, Span.empty)
      case StrC(x)  => CPat.Lit(Value.Str(x), Span.empty)
      case NumC(n)  => CPat.Lit(Value.Num(n), Span.empty)
      case DecC(d)  => CPat.Lit(Value.Dec(d), Span.empty)
      case ObjC(i) =>
        val keys = members(t).lift(i).map(objFields).getOrElse(Vector.empty).map(_._1)
        CPat.Obj(keys.zip(args).filterNot { case (_, a) => isWild(a) }, Span.empty)
      case ArrC(_, _) => CPat.Arr(args, Span.empty)

  private def isWild(p: CPat): Boolean = p match
    case _: CPat.Wildcard | _: CPat.Var => true
    case _                              => false

  /** 先頭が or の行を展開する。 */
  private def expandOr(rows: Vector[Row]): Vector[Row] =
    rows.flatMap { r =>
      r.headOption match
        case Some(CPat.Or(ps, _)) => expandOr(ps.map(_ +: r.drop(1)))
        case _                    => Vector(r)
    }

  private def specialize(cx: Ctx, c: Ctor, rows: Vector[Row], t: Type): Vector[Row] =
    expandOr(rows).flatMap(r => r.headOption.flatMap(h => cx.subPatterns(c, h, t)).map(_ ++ r.drop(1)))

  private def default(rows: Vector[Row]): Vector[Row] =
    expandOr(rows).collect { case r if r.headOption.exists(isWild) => r.drop(1) }

  private def sigma(cx: Ctx, rows: Vector[Row], t: Type): Vector[Ctor] =
    expandOr(rows).flatMap(r => r.headOption.toVector.flatMap(cx.headCtors(_, t))).distinct

  /** 先頭列のコンストラクタ集合が型のコンストラクタをすべて含むならその全体。 */
  private def complete(cx: Ctx, sig: Vector[Ctor], t: Type): Option[Vector[Ctor]] =
    cx.finiteCtors(t).filter(all => all.forall(sig.contains))

  /** 行 q は行列 rows に対して有用か（rows のどの行にも当たらず q に当たる値があるか）。 */
  private def useful(cx: Ctx, rows: Vector[Row], q: Row, types: Vector[Type]): Boolean =
    (q.headOption, types.headOption) match
      case (None, _) => rows.isEmpty
      case (Some(CPat.Or(ps, _)), _) => ps.exists(p => useful(cx, rows, p +: q.drop(1), types))
      case (Some(h), Some(t)) =>
        def via(c: Ctor): Boolean =
          cx.subPatterns(c, h, t) match
            case Some(sub) => useful(cx, specialize(cx, c, rows, t), sub ++ q.drop(1), cx.argTypes(c, t) ++ types.drop(1))
            case None      => false
        if !isWild(h) then cx.headCtors(h, t).exists(via)
        else
          complete(cx, sigma(cx, rows, t), t) match
            case Some(all) => all.exists(via)
            case None      => useful(cx, default(rows), q.drop(1), types.drop(1))
      case (Some(_), None) => rows.isEmpty

  /** rows のどの行にも当たらない値を表すパターン列（すべて網羅していれば None）。 */
  private def witness(cx: Ctx, rows: Vector[Row], types: Vector[Type]): Option[Row] =
    types.headOption match
      case None => if rows.isEmpty then Some(Vector.empty) else None
      case Some(t) =>
        val sig = sigma(cx, rows, t)
        def via(c: Ctor): Option[Row] =
          val ats = cx.argTypes(c, t)
          witness(cx, specialize(cx, c, rows, t), ats ++ types.drop(1)).map(w => cx.toPattern(c, w.take(ats.length), t) +: w.drop(ats.length))
        complete(cx, sig, t) match
          case Some(all) => all.iterator.map(via).collectFirst { case Some(w) => w }
          case None =>
            witness(cx, default(rows), types.drop(1)).map(rest => missingHead(cx, sig, t) +: rest)

  /** 先頭列に現れないコンストラクタの代表。有限なものを優先し、無限な型（数値・文字列・配列など）は _ で表す。
    * 値が 1 つしかない型（文字列リテラル型・nil）は判別用にその値を書く（例: (obj (tag "A"))）。 */
  private def missingHead(cx: Ctx, sig: Vector[Ctor], t: Type): CPat =
    if sig.isEmpty then
      cx.finiteCtors(t) match
        case Some(Vector(c @ (StrC(_) | NilC))) => cx.toPattern(c, Vector.empty, t)
        case _                                  => wild
    else
      cx.someFiniteCtors(t).find(c => !sig.contains(c)) match
        case Some(c) =>
          val ats = cx.argTypes(c, t)
          cx.toPattern(c, witness(cx, Vector.empty, ats).getOrElse(Vector.fill(ats.length)(wild)), t)
        case None => wild

  private val MaxMissing = 16

  def checkExhaustive(scrutinee: Type, arms: Vector[CPat], s: Subst, aliases: Types.AliasEnv): ExhaustiveResult =
    val cx = Ctx(s, aliases)
    val types = Vector(scrutinee)
    val rows0: Vector[Row] = arms.map(Vector(_))
    @scala.annotation.tailrec
    def collect(rows: Vector[Row], acc: Vector[CPat]): Vector[CPat] =
      if acc.length >= MaxMissing then acc
      else
        witness(cx, rows, types).flatMap(_.headOption) match
          case Some(w) => collect(rows :+ Vector(w), acc :+ w)
          case None    => acc
    val missing = collect(rows0, Vector.empty)
    val redundant = (1 until arms.length).toVector.filterNot(i => useful(cx, rows0.take(i), rows0(i), types))
    ExhaustiveResult(missing, redundant)

  def patternEqual(a: CPat, b: CPat): Boolean = (a, b) match
    case (_: CPat.Wildcard, _: CPat.Wildcard) => true
    case (CPat.Var(x, _), CPat.Var(y, _))     => x == y
    case (CPat.Lit(x, _), CPat.Lit(y, _))     => x == y
    case (CPat.Obj(xs, _), CPat.Obj(ys, _)) =>
      xs.length == ys.length && xs.zip(ys).forall { case ((n, x), (m, y)) => n == m && patternEqual(x, y) }
    case (CPat.Arr(xs, _), CPat.Arr(ys, _)) => xs.length == ys.length && xs.zip(ys).forall((x, y) => patternEqual(x, y))
    case (CPat.Or(xs, _), CPat.Or(ys, _))   => xs.length == ys.length && xs.zip(ys).forall((x, y) => patternEqual(x, y))
    case _                                  => false

  /** 診断メッセージ用のパターン印字（貼れる UmeLisp パターン）。 */
  def printPattern(p: CPat): String = p match
    case _: CPat.Wildcard => "_"
    case CPat.Var(n, _)   => n
    case CPat.Lit(v, _) =>
      v match
        case Value.Nil     => "nil"
        case Value.Str(s)  => Types.jsonString(s)
        case Value.Num(n)  => lists.util.NumFmt.shortest(n)
        case Value.Bool(b) => b.toString
        case Value.Dec(d)  => lists.util.Decimal.fmt(d) + "d"
        case _             => "_"
    case CPat.Obj(fs, _) => if fs.isEmpty then "(obj)" else s"(obj ${fs.map((n, sub) => s"($n ${printPattern(sub)})").mkString(" ")})"
    case CPat.Arr(es, _) => if es.isEmpty then "(Array)" else s"(Array ${es.map(printPattern).mkString(" ")})"
    case CPat.Or(ps, _)  => s"(or ${ps.map(printPattern).mkString(" ")})"
