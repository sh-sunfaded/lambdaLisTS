package lists.backend

import lists.ast.*
import lists.diag.Span
import lists.effect.Effects
import lists.typeck.Stdlib
import lists.util.NumFmt

import scala.annotation.tailrec
import scala.collection.immutable.{TreeMap, TreeSet}

/** 生成コードの断片: テキストまたはソースマップ位置の印。 */
enum Piece:
  case Txt(s: String)
  case Mark(span: Span, name: Option[String])

final case class PropSpec(name: String, params: Vector[CParam], body: Core, js: String)

/** 生成状態（fresh カウンタ、使用 stdlib、example 番号、prop 仕様）。 */
final case class GSt(counter: Int, used: TreeSet[String], exampleIdx: Int, props: Vector[PropSpec])

/** 状態 + 出力（Piece 列）を持つ純粋モナド。 */
final case class G[+A](run: GSt => (A, GSt, Vector[Piece])):
  def map[B](f: A => B): G[B] = G { st =>
    val (a, s1, o1) = run(st)
    (f(a), s1, o1)
  }
  def flatMap[B](f: A => G[B]): G[B] = G { st =>
    val (a, s1, o1) = run(st)
    val (b, s2, o2) = f(a).run(s1)
    (b, s2, o1 ++ o2)
  }
  def withFilter(p: A => Boolean): G[A] = this

object G:
  def pure[A](a: A): G[A] = G(st => (a, st, Vector.empty))
  val unit: G[Unit] = pure(())
  def w(s: String): G[Unit] = G(st => ((), st, Vector(Piece.Txt(s))))
  def line(s: String): G[Unit] = w(s + "\n")
  def mark(span: Span, name: Option[String]): G[Unit] = G(st => ((), st, Vector(Piece.Mark(span, name))))
  val fresh: G[Int] = G(st => (st.counter + 1, st.copy(counter = st.counter + 1), Vector.empty))
  def use(name: String): G[Unit] = G(st => ((), st.copy(used = st.used + name), Vector.empty))
  def nextExample: G[Int] = G(st => (st.exampleIdx, st.copy(exampleIdx = st.exampleIdx + 1), Vector.empty))
  def addProp(p: PropSpec): G[Int] = G(st => (st.props.length, st.copy(props = st.props :+ p), Vector.empty))
  def seq(gs: G[Unit]*): G[Unit] = seqAll(gs.toVector)
  def seqAll(gs: Vector[G[Unit]]): G[Unit] = G { st =>
    gs.foldLeft(((), st, Vector.empty[Piece])) { case ((_, s, o), g) =>
      val (_, s1, o1) = g.run(s)
      ((), s1, o ++ o1)
    }
  }
  def sepBy(gs: Vector[G[Unit]], sep: String): G[Unit] =
    seqAll(gs.zipWithIndex.map { case (g, i) => if i == 0 then g else seq(w(sep), g) })

enum TailKind:
  case Normal, SelfLoop, Trampoline

enum TailCtx:
  case SelfLoop(fnJs: String, params: Vector[String])
  case Trampoline(members: Set[String])

/** 文脈（再帰で引き回す不変の値）。 */
final case class Cx(inAsync: Boolean, hostStack: List[String], tail: Option[TailCtx])

object JsNames:
  private val Reserved: Set[String] = Set(
    "await", "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete",
    "do", "else", "enum", "export", "extends", "false", "finally", "for", "function", "if",
    "implements", "import", "in", "instanceof", "interface", "let", "new", "null", "package",
    "private", "protected", "public", "return", "static", "super", "switch", "this", "throw",
    "true", "try", "typeof", "undefined", "var", "void", "while", "with", "yield")

  val RuntimeExports: Vector[String] = Vector("ok", "err", "structuralEqual")

  /** 利用者のシンボル名 → JS 識別子（§12.3）。
    * 単射にする: `-` → `_`（kebab-case 強制により利用者名に `_` は現れない）、
    * それ以外の記号は `$` + 固有コード（利用者名は英字始まりで `$` を含まないため衝突しない）。
    * 例: `foo?` → `foo$q`、`foo-q` → `foo_q`、`a?b` → `a$qb`。予約語は `$` 接頭辞で回避。 */
  def jsName(name: String): String =
    val n1 = name.flatMap {
      case '-' => "_"
      case '?' => "$q"
      case '!' => "$bang"
      case '<' => "$lt"
      case '>' => "$gt"
      case '=' => "$eq"
      case c   => c.toString
    }
    if Reserved.contains(n1) then "$" + n1 else n1

  /** stdlib 名の旧来の写像（`$stdlib_` 接頭辞で利用者名と名前空間が分かれているため変更しない）。 */
  private def legacyName(name: String): String =
    val n0 = name
      .replace("->", "_to_").replace("<=", "_le_").replace(">=", "_ge_")
      .replace("<", "_lt_").replace(">", "_gt_").replace("=", "_eq_").replace("-", "_")
    if n0.endsWith("?") then n0.dropRight(1) + "_q" else n0

  private def stdlibAlias(name: String): Option[String] = name match
    case "+"  => Some("add")
    case "-"  => Some("sub")
    case "*"  => Some("mul")
    case "/"  => Some("div")
    case "<"  => Some("lt")
    case ">"  => Some("gt")
    case "<=" => Some("le")
    case ">=" => Some("ge")
    case "="  => Some("eq")
    case _    => None

  def stdlibJsName(name: String): String = stdlibAlias(name) match
    case Some(a) => "$stdlib_" + a
    case None    => "$stdlib_" + legacyName(name)

  def litJs(v: Value): String = v match
    case Value.Nil    => "null"
    case Value.Str(s) => lists.ast.Types.jsonString(s)
    case Value.Num(n) =>
      if n.isNaN then "NaN"
      else if n.isInfinity then (if n > 0 then "Infinity" else "-Infinity")
      else NumFmt.shortest(n)
    case Value.Bool(b) => if b then "true" else "false"
    case Value.Dec(d)  => d.toString + "n"
    case _             => "null"

/** Core 走査の補助。 */
object Cores:
  def children(e: Core): Vector[Core] = e match
    case _: Core.Lit | _: Core.Var | _: Core.Error => Vector.empty
    case Core.Lam(_, _, b, _, _)                  => Vector(b)
    case Core.App(f, as, _)                       => f +: as
    case Core.Let(_, r, b, _)                     => Vector(r, b)
    case Core.If(c, t, f, _)                      => Vector(c, t, f)
    case Core.Match(s, arms, _)                   => s +: arms.map(_.body)
    case Core.Obj(fs, _)                          => fs.map(_._2)
    case Core.Field(o, _, _)                      => Vector(o)
    case Core.EffectCall(_, _, as, _)             => as
    case Core.Do(bs, b, _)                        => bs.map(_.expr) :+ b

  def exists(e: Core)(p: Core => Boolean): Boolean = p(e) || children(e).exists(exists(_)(p))

  def hasEffectCall(e: Core): Boolean = Effects.findEffectCalls(e).nonEmpty
  def callsImpure(e: Core, impure: Set[String]): Boolean = Effects.findDefnCalls(e).exists(c => impure.contains(c.callee))
  def usesDecimal(e: Core): Boolean = exists(e) {
    case Core.Lit(Value.Dec(_), _) => true
    case Core.Var(n, _)            => n == "to-dec" || n == "to-num"
    case _                         => false
  }
  def containsError(e: Core): Boolean = exists(e) { case _: Core.Error => true; case _ => false }

object Tail:
  enum Callee:
    case Defn(name: String)
    case Indirect

  def collect(e: Core, inTail: Boolean, defnNames: Set[String], importNames: Set[String]): Vector[Callee] = e match
    case Core.App(f, args, _) =>
      val here: Vector[Callee] =
        if !inTail then Vector.empty
        else f match
          case Core.Var(name, _) =>
            if defnNames.contains(name) then Vector(Callee.Defn(name))
            else if !JsNames.RuntimeExports.contains(name) && !Stdlib.schemes.contains(name) && !importNames.contains(name) then
              Vector(Callee.Indirect)
            else Vector.empty
          case _ => Vector(Callee.Indirect)
      here ++ collect(f, false, defnNames, importNames) ++ args.flatMap(collect(_, false, defnNames, importNames))
    case _: Core.Lam => Vector.empty
    case Core.Let(_, r, b, _) => collect(r, false, defnNames, importNames) ++ collect(b, inTail, defnNames, importNames)
    case Core.If(c, t, f, _) =>
      collect(c, false, defnNames, importNames) ++ collect(t, inTail, defnNames, importNames) ++ collect(f, inTail, defnNames, importNames)
    case Core.Match(s, arms, _) =>
      collect(s, false, defnNames, importNames) ++ arms.flatMap(a => collect(a.body, inTail, defnNames, importNames))
    case Core.Obj(fs, _) => fs.flatMap(f => collect(f._2, false, defnNames, importNames))
    case Core.Field(o, _, _) => collect(o, false, defnNames, importNames)
    case Core.Do(bs, b, _) => bs.flatMap(x => collect(x.expr, false, defnNames, importNames)) ++ collect(b, inTail, defnNames, importNames)
    case _ => Vector.empty

  def reachable(start: String, graph: Map[String, Set[String]]): Set[String] =
    @tailrec def go(stack: List[String], seen: Set[String]): Set[String] = stack match
      case Nil => seen
      case n :: rest =>
        if seen.contains(n) then go(rest, seen)
        else go(graph.getOrElse(n, Set.empty).toList ++ rest, seen + n)
    go(List(start), Set.empty)

  final case class Analysis(kinds: Map[String, TailKind], scc: Map[String, Set[String]])

  def analyze(defs: Vector[CoreDef]): Analysis =
    val defnNames: Set[String] = defs.collect { case d: CoreDef.Defn => d.name }.toSet
    val importNames: Set[String] = defs.collect { case i: CoreDef.Import => i.names }.flatten.toSet
    val callees: Map[String, Vector[Callee]] =
      defs.collect { case d: CoreDef.Defn => d.name -> collect(d.body, true, defnNames, importNames) }.toMap
    val graph: Map[String, Set[String]] = callees.map { case (n, cs) =>
      n -> cs.collect { case Callee.Defn(x) => x }.toSet
    }
    val entries = defnNames.toVector.map { name =>
      val out = callees.getOrElse(name, Vector.empty)
      val edges = graph.getOrElse(name, Set.empty)
      val hasIndirect = out.contains(Callee.Indirect)
      val selfEdge = edges.contains(name)
      val reachFrom = reachable(name, graph)
      val members = graph.keySet.filter(m => reachFrom.contains(m) && reachable(m, graph).contains(name))
      val kind =
        if edges.isEmpty && !hasIndirect then TailKind.Normal
        else if members.size > 1 then TailKind.Trampoline
        else if selfEdge && !hasIndirect then TailKind.SelfLoop
        else if hasIndirect then TailKind.Trampoline
        else TailKind.Normal
      (name, kind, members)
    }
    Analysis(entries.map(e => e._1 -> e._2).toMap, entries.map(e => e._1 -> e._3).toMap)
