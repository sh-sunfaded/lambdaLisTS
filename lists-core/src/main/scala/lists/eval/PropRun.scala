package lists.eval

import lists.ast.*
import lists.util.{Decimal, NumFmt, Rng}

import scala.annotation.tailrec

/** prop 評価（M22）: 型から値を生成し、失敗時は反例を縮小する。同じシードなら同じ結果（決定性）。 */
object PropRun:
  val DefaultMaxTrials: Int = 100
  val MaxGenDepth: Int = 6

  private val StrCharset: Vector[String] = Vector("a", "b", "0", "1", " ", "あ", "😀")
  private val NumBoundaries: Vector[Double] = Vector(0.0, 1.0, -1.0, 9007199254740992.0, -9007199254740992.0)

  /** 生成: (値または None, 次の乱数状態)。None でも消費した乱数は進む。 */
  type Gen = (Option[Value], Rng)

  private def sequence(n: Int, rng: Rng)(f: Rng => Gen): (Option[Vector[Value]], Rng) =
    @tailrec def go(i: Int, acc: Vector[Value], r: Rng): (Option[Vector[Value]], Rng) =
      if i >= n then (Some(acc), r)
      else
        f(r) match
          case (Some(v), r1) => go(i + 1, acc :+ v, r1)
          case (None, r1)    => (None, r1)
    go(0, Vector.empty, rng)

  def genValue(ty: Type, aliases: Types.AliasEnv, rng: Rng, depth: Int): Gen =
    if depth > MaxGenDepth then (minValue(ty, aliases), rng)
    else
      Types.normalizeType(ty, aliases) match
        case Type.Nil => (Some(Value.Nil), rng)
        case Type.Bool =>
          val (b, r) = rng.genBool
          (Some(Value.Bool(b)), r)
        case Type.Dec =>
          val (b, r) = rng.genBool
          if b then
            val table = Vector(BigInt(0), BigInt(1), BigInt(-1), Decimal.S, -Decimal.S, Decimal.DecMax, -Decimal.DecMax)
            val (i, r2) = r.genRange(0, 6)
            (Some(Value.Dec(table(i.toInt))), r2)
          else
            val (x, r2) = r.genRange(0, 2L * Decimal.S.toLong)
            (Some(Value.Dec(BigInt(java.lang.Long.toUnsignedString(x)) - Decimal.S)), r2)
        case Type.Num =>
          val (b, r) = rng.genBool
          if b then
            val (i, r2) = r.genRange(0, (NumBoundaries.length - 1).toLong)
            (Some(Value.Num(NumBoundaries(i.toInt))), r2)
          else
            val (x, r2) = r.genRange(0, 200)
            (Some(Value.Num(x.toDouble - 100.0)), r2)
        case Type.Str =>
          val (len, r) = rng.genRange(0, 8)
          val (chars, r2) = (0 until len.toInt).foldLeft((Vector.empty[String], r)) { case ((acc, rr), _) =>
            val (i, rn) = rr.genRange(0, (StrCharset.length - 1).toLong)
            (acc :+ StrCharset(i.toInt), rn)
          }
          (Some(Value.Str(chars.mkString)), r2)
        case Type.Lit(l) => (Some(Value.Str(l)), rng)
        case Type.Arr(t) =>
          val (z, r) = rng.genRange(0, 2)
          val (len, r1) = if z == 0 then (0L, r) else r.genRange(0, 6)
          val (xs, r2) = sequence(len.toInt, r1)(genValue(t, aliases, _, depth + 1))
          (xs.map(Value.Arr(_)), r2)
        case Type.Obj(fields) =>
          val fs = fields.toVector
          val (xs, r) = fs.foldLeft((Option(Vector.empty[(String, Value)]), rng)) {
            case ((None, rr), _) => (None, rr)
            case ((Some(acc), rr), (k, ft)) =>
              genValue(ft, aliases, rr, depth + 1) match
                case (Some(v), rn) => (Some(acc :+ (k -> v)), rn)
                case (None, rn)    => (None, rn)
          }
          (xs.map(kv => Value.Obj(Keys.mapOf(kv))), r)
        case Type.Union(members) =>
          val (i, r) = rng.genRange(0, (math.max(members.length, 1) - 1).toLong)
          members.lift(i.toInt) match
            case Some(m) => genValue(m, aliases, r, depth + 1)
            case None    => (None, r)
        case Type.Res(t, e) =>
          val (b, r) = rng.genBool
          if b then
            val (v, r2) = genValue(t, aliases, r, depth + 1)
            (v.map(Value.Ok(_)), r2)
          else
            val (v, r2) = genValue(e, aliases, r, depth + 1)
            (v.map(Value.Err(_)), r2)
        case _ => (None, rng)

  def minValue(ty: Type, aliases: Types.AliasEnv): Option[Value] =
    Types.normalizeType(ty, aliases) match
      case Type.Nil  => Some(Value.Nil)
      case Type.Bool => Some(Value.Bool(false))
      case Type.Num  => Some(Value.Num(0.0))
      case Type.Dec  => Some(Value.Dec(BigInt(0)))
      case Type.Str  => Some(Value.Str(""))
      case Type.Lit(l) => Some(Value.Str(l))
      case Type.Arr(_) => Some(Value.Arr(Vector.empty))
      case Type.Obj(fields) =>
        fields.foldLeft(Option(Vector.empty[(String, Value)])) { case (acc, (k, v)) =>
          acc.flatMap(a => minValue(v, aliases).map(x => a :+ (k -> x)))
        }.map(kv => Value.Obj(Keys.mapOf(kv)))
      case Type.Union(ms) =>
        if ms.exists(m => Types.normalizeType(m, aliases) == Type.Nil) then Some(Value.Nil)
        else ms.headOption.flatMap(minValue(_, aliases))
      case Type.Res(_, e) => minValue(e, aliases).map(Value.Err(_))
      case _              => None

  private def cpLen(s: String): Int = s.codePointCount(0, s.length)

  def valueSize(v: Value): Int = v match
    case Value.Nil | Value.Bool(_) => 0
    case Value.Dec(s)  => if s == 0 then 0 else 1 + s.abs.toString.length
    case Value.Num(n)  => if n == 0.0 then 0 else 1 + NumFmt.shortest(n.abs).length
    case Value.Str(s)  => cpLen(s)
    case Value.Arr(xs) => 1 + xs.map(valueSize).sum
    case Value.Obj(m)  => 1 + m.valuesIterator.map(valueSize).sum
    case Value.Ok(x)   => 1 + valueSize(x)
    case Value.Err(x)  => 1 + valueSize(x)
    case _             => Int.MaxValue / 2

  def shrinkCandidates(v: Value, ty: Type, aliases: Types.AliasEnv): Vector[Value] =
    (v, Types.normalizeType(ty, aliases)) match
      case (Value.Dec(s), Type.Dec) =>
        if s != 0 then
          val half = s / 2
          Value.Dec(BigInt(0)) +: (if half != s then Vector(Value.Dec(half)) else Vector.empty)
        else Vector.empty
      case (Value.Num(n), Type.Num) =>
        if n != 0.0 then
          val half = n / 2.0
          Value.Num(0.0) +: (if half != n then Vector(Value.Num(half)) else Vector.empty)
        else Vector.empty
      case (Value.Str(s), Type.Str) =>
        val cps = s.codePoints.toArray.toVector.map(cp => new String(Character.toChars(cp)))
        if cps.nonEmpty then
          Vector(Value.Str(""), Value.Str(cps.take(cps.length / 2).mkString), Value.Str(cps.dropRight(1).mkString))
        else Vector.empty
      case (Value.Arr(xs), Type.Arr(t)) =>
        if xs.isEmpty then Vector.empty
        else
          val base = Vector(Value.Arr(Vector.empty), Value.Arr(xs.dropRight(1)), Value.Arr(xs.drop(1)), Value.Arr(xs.take(xs.length / 2)))
          val perElem = xs.zipWithIndex.flatMap { case (x, i) =>
            shrinkCandidates(x, t, aliases).headOption.filter(c => valueSize(c) < valueSize(x)).map(c => Value.Arr(xs.updated(i, c)))
          }
          base ++ perElem
      case (Value.Bool(b), Type.Bool) => if b then Vector(Value.Bool(false)) else Vector.empty
      case (Value.Obj(m), Type.Obj(fields)) =>
        m.toVector.flatMap { case (k, x) =>
          fields.get(k).toVector.flatMap { ft =>
            shrinkCandidates(x, ft, aliases).filter(c => valueSize(c) < valueSize(x)).map(c => Value.Obj(m.updated(k, c)))
          }
        }
      case (Value.Ok(x), Type.Res(t, _)) =>
        shrinkCandidates(x, t, aliases).filter(c => valueSize(c) < valueSize(x)).map(Value.Ok(_))
      case (Value.Err(x), Type.Res(_, e)) =>
        shrinkCandidates(x, e, aliases).filter(c => valueSize(c) < valueSize(x)).map(Value.Err(_))
      case (_, Type.Union(ms)) =>
        ms.flatMap(m => shrinkCandidates(v, m, aliases).filter(c => valueSize(c) < valueSize(v)))
      case _ => Vector.empty

  enum Outcome:
    case Pass(trials: Int)
    case Fail(trials: Int, counterexample: Vector[(String, Value)], shrunk: Vector[(String, Value)], error: Option[String])
    case NotGeneratable(param: String)

  /** prop を評価する。(結果, 更新後の評価状態)。 */
  def runProp(
      name: String,
      params: Vector[CParam],
      body: Core,
      globals: Interp.Globals,
      aliases: Types.AliasEnv,
      seed: Long,
      maxTrials: Int,
      st0: EvSt
  ): (Outcome, EvSt) =
    params.find(p => !lists.typeck.Prop.isGeneratable(p.ty, aliases)) match
      case Some(p) => (Outcome.NotGeneratable(p.name), st0)
      case None =>
        val f = Value.Closure(params, body, Keys.emptyMap, Some(name))
        def call(args: Vector[Value], st: EvSt): Interp.Out = Interp.apply(f, args, globals, st.copy(depth = 0))
        def fails(args: Vector[Value], st: EvSt): (Boolean, EvSt) =
          val (r, s1) = call(args, st)
          (r != Right(Value.Bool(true)), s1)

        def shrink(args0: Vector[Value], st0: EvSt): (Vector[Value], EvSt) =
          @tailrec def loop(args: Vector[Value], st: EvSt): (Vector[Value], EvSt) =
            // 引数を順に見て最初に「失敗し続ける小さい候補」が見つかった時点で置き換えて繰り返す
            @tailrec def findImprove(i: Int, s: EvSt): (Option[Vector[Value]], EvSt) =
              if i >= args.length then (None, s)
              else
                @tailrec def tryC(cs: List[Value], s2: EvSt): (Option[Vector[Value]], EvSt) = cs match
                  case Nil => (None, s2)
                  case c :: tl =>
                    if valueSize(c) >= valueSize(args(i)) then tryC(tl, s2)
                    else
                      val trial = args.updated(i, c)
                      val (f1, s3) = fails(trial, s2)
                      if f1 then (Some(trial), s3) else tryC(tl, s3)
                tryC(shrinkCandidates(args(i), params(i).ty, aliases).toList, s) match
                  case (Some(t), s4) => (Some(t), s4)
                  case (None, s4)    => findImprove(i + 1, s4)
            findImprove(0, st) match
              case (Some(t), s1) => loop(t, s1)
              case (None, s1)    => (args, s1)
          loop(args0, st0)

        def failure(trials: Int, args: Vector[Value], error: Option[String], st: EvSt): (Outcome, EvSt) =
          val (shrunk, st1) = shrink(args, st)
          val names = params.map(_.name)
          (Outcome.Fail(trials, names.zip(shrunk), names.zip(shrunk), error), st1)

        @tailrec def trialsLoop(trials: Int, rng: Rng, st: EvSt): (Outcome, EvSt) =
          if trials >= maxTrials then (Outcome.Pass(trials), st)
          else
            val n = trials + 1
            val (args, rng1) = params.foldLeft((Vector.empty[Value], rng)) { case ((acc, r), p) =>
              val (v, r1) = genValue(p.ty, aliases, r, 0)
              (acc :+ v.getOrElse(Value.Nil), r1)
            }
            call(args, st) match
              case (Right(Value.Bool(true)), s1) => trialsLoop(n, rng1, s1)
              case (Right(Value.Bool(false)), s1) => failure(n, args, None, s1)
              case (Right(other), s1) =>
                failure(n, args, Some(s"prop 本体は bool を返すべきですが ${Values.print(other)} が返りました"), s1)
              case (Left(e), s1) => failure(n, args, Some(e.message), s1)
        trialsLoop(0, Rng(seed), st0)

  // ---------- 印字（fix テンプレート） ----------

  def valueToLit(v: Value): String = v match
    case Value.Str(s)  => Types.jsonString(s)
    case Value.Num(_)  => Values.print(v)
    case Value.Bool(b) => b.toString
    case Value.Nil     => "nil"
    case Value.Arr(xs) => s"(array ${xs.map(valueToLit).mkString(" ")})"
    case Value.Obj(m)  => s"(obj ${m.toVector.map { case (k, x) => s"($k ${valueToLit(x)})" }.mkString(" ")})"
    case Value.Ok(x)   => s"(ok ${valueToLit(x)})"
    case Value.Err(x)  => s"(err ${valueToLit(x)})"
    case Value.Dec(s)  => Decimal.fmt(s)
    case _             => "<fn>"

  def printCore(e: Core): String = e match
    case Core.Lit(v, _)      => valueToLit(v)
    case Core.Var(n, _)      => n
    case Core.App(f, as, _)  => s"(${printCore(f)} ${as.map(printCore).mkString(" ")})"
    case Core.If(c, t, f, _) => s"(if ${printCore(c)} ${printCore(t)} ${printCore(f)})"
    case Core.Let(n, r, b, _) => s"(let [$n ${printCore(r)}] ${printCore(b)})"
    case Core.Field(o, n, _) => s"${printCore(o)}.$n"
    case Core.Obj(fs, _)     => s"(obj ${fs.map { case (k, c) => s"($k ${printCore(c)})" }.mkString(" ")})"
    case _                   => "<expr>"

  def substParams(body: Core, params: Vector[CParam], values: Vector[Value]): Core =
    val map: Map[String, Value] = params.map(_.name).zip(values).toMap
    def go(e: Core): Core = e match
      case Core.Var(n, sp)       => map.get(n).fold(e)(v => Core.Lit(v, sp))
      case Core.App(f, as, sp)   => Core.App(go(f), as.map(go), sp)
      case Core.Let(n, r, b, sp) => Core.Let(n, go(r), go(b), sp)
      case Core.If(c, t, f, sp)  => Core.If(go(c), go(t), go(f), sp)
      case Core.Obj(fs, sp)      => Core.Obj(fs.map { case (k, c) => (k, go(c)) }, sp)
      case Core.Field(o, n, sp)  => Core.Field(go(o), n, sp)
      case other                 => other
    go(body)

  /** REPL prop op の応答 JSON 文字列。 */
  def resultJson(id: String, name: String, seed: Long, params: Vector[CParam], body: Core, outcome: Outcome): String =
    import JsonOut.*
    outcome match
      case Outcome.Pass(trials) =>
        obj("id" -> id, "ok" -> "true", "prop" -> str(name), "seed" -> str(lists.util.Rng.formatSeed(seed)), "trials" -> int(trials.toLong))
      case Outcome.NotGeneratable(p) =>
        obj("id" -> id, "ok" -> "false", "errors" -> arr(Vector(obj(
          "kind" -> str("type-mismatch"),
          "message" -> str(s"prop '$name' の forall パラメータ '$p' は生成できない型です（関数型など）")))))
      case Outcome.Fail(trials, cex, shrunk, error) =>
        val bodyLit = printCore(substParams(body, params, shrunk.map(_._2)))
        val base = Vector(
          "id" -> id, "ok" -> "false", "prop" -> str(name), "seed" -> str(lists.util.Rng.formatSeed(seed)), "trials" -> int(trials.toLong),
          "counterexample" -> obj(cex.map { case (n, v) => n -> value(v) }*),
          "shrunk" -> obj(shrunk.map { case (n, v) => n -> value(v) }*),
          "fix" -> obj("op" -> str("insert"), "path" -> str(s"(prop $name)"), "template" -> str(s"(example $bodyLit => false)")))
        obj((base ++ error.map(e => "error" -> str(e)))*)
