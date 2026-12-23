package lists.ast

import scala.collection.immutable.TreeMap
import Keys.given

/** 型ユーティリティ（§6）: 構造的等価・正規化・印字。 */
object Types:
  type AliasEnv = Map[String, Type]
  val noAliases: AliasEnv = Map.empty

  def structuralEqual(a: Type, b: Type): Boolean = (a, b) match
    case (Type.Num, Type.Num) | (Type.Dec, Type.Dec) | (Type.Str, Type.Str) | (Type.Bool, Type.Bool) | (Type.Nil, Type.Nil) => true
    case (Type.Lit(x), Type.Lit(y)) => x == y
    case (Type.Var(x), Type.Var(y)) => x == y
    case (Type.Alias(x), Type.Alias(y)) => x == y
    case (Type.Arr(x), Type.Arr(y)) => structuralEqual(x, y)
    case (Type.Union(xs), Type.Union(ys)) =>
      xs.length == ys.length && {
        val (ok, _) = xs.foldLeft((true, Vector.fill(ys.length)(false))) { case ((good, used), x) =>
          if !good then (false, used)
          else
            ys.indices.find(i => !used(i) && structuralEqual(x, ys(i))) match
              case Some(i) => (true, used.updated(i, true))
              case None    => (false, used)
        }
        ok
      }
    case (Type.Obj(x), Type.Obj(y)) =>
      x.size == y.size && x.forall { case (k, v) => y.get(k).exists(yv => structuralEqual(v, yv)) }
    case (Type.Res(x1, x2), Type.Res(y1, y2)) => structuralEqual(x1, y1) && structuralEqual(x2, y2)
    case (Type.Fn(xs, xr), Type.Fn(ys, yr)) =>
      xs.length == ys.length && xs.zip(ys).forall((x, y) => structuralEqual(x, y)) && structuralEqual(xr, yr)
    case _ => false

  def normalizeUnion(members: Vector[Type], aliases: AliasEnv): Vector[Type] =
    val dedup = members.foldLeft(Vector.empty[Type]) { (out, m) =>
      if out.exists(o => structuralEqual(o, m)) then out else out :+ m
    }
    dedup.sortBy(t => printType(t, aliases))(using Keys.codePointOrdering)

  def normalizeType(t: Type, aliases: AliasEnv): Type = norm(t, aliases, Set.empty)

  private def norm(t: Type, aliases: AliasEnv, seen: Set[String]): Type = t match
    case Type.Alias(name) =>
      if seen.contains(name) then t
      else
        aliases.get(name) match
          case None      => t
          case Some(def_) => norm(def_, aliases, seen + name)
    case Type.Union(ms) =>
      val flat = ms.flatMap { m =>
        norm(m, aliases, seen) match
          case Type.Union(inner) => inner
          case other             => Vector(other)
      }
      Type.Union(normalizeUnion(flat, aliases))
    case Type.Arr(e) => Type.Arr(norm(e, aliases, seen))
    case Type.Obj(fs) => Type.Obj(fs.map { case (k, v) => (k, norm(v, aliases, seen)) })
    case Type.Res(o, e) => Type.Res(norm(o, aliases, seen), norm(e, aliases, seen))
    case Type.Fn(ps, r) => Type.Fn(ps.map(norm(_, aliases, seen)), norm(r, aliases, seen))
    case other => other

  def findUnresolvedAlias(t: Type): Option[String] = t match
    case Type.Alias(n) => Some(n)
    case Type.Arr(e) => findUnresolvedAlias(e)
    case Type.Union(ms) => ms.iterator.flatMap(findUnresolvedAlias).nextOption()
    case Type.Obj(fs) => fs.valuesIterator.flatMap(findUnresolvedAlias).nextOption()
    case Type.Res(o, e) => findUnresolvedAlias(o).orElse(findUnresolvedAlias(e))
    case Type.Fn(ps, r) => ps.iterator.flatMap(findUnresolvedAlias).nextOption().orElse(findUnresolvedAlias(r))
    case _ => None

  def jsonString(s: String): String = ujson.write(ujson.Str(s))

  def printType(t: Type, aliases: AliasEnv): String = pr(t, aliases, Set.empty, false)

  /** ソースとして貼れる型表記（関数型の引数に名前 a0, a1… を付ける。§3.3）。 */
  def printTypeSource(t: Type, aliases: AliasEnv): String = pr(t, aliases, Set.empty, true)
  def printTypePlain(t: Type): String = printType(t, noAliases)

  /** §9.3: 型 t の値として型検査を通るプレースホルダ式（UmeLisp ソース）。決められない型（型変数など）は None。 */
  def placeholder(t: Type, aliases: AliasEnv): Option[String] =
    def go(t: Type, seen: Set[String]): Option[String] = t match
      case Type.Num    => Some("0")
      case Type.Dec    => Some("0.0d")
      case Type.Str    => Some("\"\"")
      case Type.Bool   => Some("false")
      case Type.Nil    => Some("nil")
      case Type.Lit(v) => Some(jsonString(v))
      case Type.Arr(_) => Some("(array)")
      case Type.Union(ms) =>
        if ms.contains(Type.Nil) then Some("nil") else ms.iterator.map(go(_, seen)).collectFirst { case Some(x) => x }
      case Type.Obj(fs) =>
        val parts = fs.toVector.map { case (k, v) => go(v, seen).map(x => s"($k $x)") }
        if parts.forall(_.isDefined) then Some(("obj" +: parts.flatten).mkString("(", " ", ")")) else None
      case Type.Res(ok, _) => go(ok, seen).map(x => s"(ok $x)")
      case Type.Fn(ps, r) =>
        go(r, seen).map { rb =>
          val params = ps.zipWithIndex.map { case (pt, i) => s" (x$i : ${printTypeSource(pt, aliases)})" }.mkString
          s"(fn$params : ${printTypeSource(r, aliases)} $rb)"
        }
      case Type.Var(_) => None
      case Type.Alias(name) =>
        if seen.contains(name) then None
        else aliases.get(name).flatMap(d => go(normalizeType(d, aliases), seen + name))
    go(t, Set.empty)

  private def pr(t: Type, aliases: AliasEnv, seen: Set[String], src: Boolean): String = t match
    case Type.Num => "number"
    case Type.Dec => "decimal"
    case Type.Str => "string"
    case Type.Bool => "bool"
    case Type.Nil => "nil"
    case Type.Lit(v) => jsonString(v)
    case Type.Var(id) => s"?$id"
    case Type.Alias(name) =>
      aliases.get(name) match
        case Some(d) if !seen.contains(name) => pr(normalizeType(d, aliases), aliases, seen + name, src)
        case _                               => name
    case Type.Arr(e) => s"(Array ${pr(e, aliases, seen, src)})"
    case Type.Union(ms0) =>
      val ms = normalizeUnion(ms0, aliases)
      val nonNil = ms.filter(m => m != Type.Nil)
      if nonNil.length == 1 && ms.length == 2 then s"(Option ${pr(nonNil(0), aliases, seen, src)})"
      else s"(union ${ms.map(pr(_, aliases, seen, src)).mkString(" ")})"
    case Type.Obj(fs) =>
      val body = fs.toVector.map {
        case (k, Type.Lit(l)) => s"($k ${jsonString(l)})"
        case (k, v)           => s"($k : ${pr(v, aliases, seen, src)})"
      }.mkString(" ")
      s"(obj $body)"
    case Type.Res(o, e) => s"(Result ${pr(o, aliases, seen, src)} ${pr(e, aliases, seen, src)})"
    case Type.Fn(ps, r) =>
      if src then s"(fn${ps.zipWithIndex.map { case (pt, i) => s" (a$i : ${pr(pt, aliases, seen, src)})" }.mkString} : ${pr(r, aliases, seen, src)})"
      else s"(fn (${ps.map(pr(_, aliases, seen, src)).mkString(" ")}) : ${pr(r, aliases, seen, src)})"
