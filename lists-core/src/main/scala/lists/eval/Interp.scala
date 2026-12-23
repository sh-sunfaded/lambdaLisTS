package lists.eval

import lists.ast.*
import lists.util.{Decimal, NumFmt}
import scala.annotation.tailrec
import scala.collection.immutable.TreeMap

/** 評価状態: 再帰深さ・defn 呼び出し回数・host 呼び出し記録。 */
final case class EvSt(depth: Int, calls: TreeMap[String, Int], hostLog: Vector[HostCall], nest: Int)

object EvSt:
  val empty: EvSt = EvSt(0, Keys.emptyMap, Vector.empty, 0)

object Interp:
  type Globals = TreeMap[String, Value]
  type Env = TreeMap[String, Value]
  /** 評価結果: 値（またはエラー）と、エラー時にも保持される評価状態。 */
  type Out = (Either[EvalError, Value], EvSt)

  val MaxCallDepth: Int = 10000

  private def rt(msg: String): EvalError = EvalError.Runtime(msg)

  // ---------- 組み込み関数 ----------

  val builtinNames: Vector[String] = Vector(
    "+", "-", "*", "/", "<", ">", "<=", ">=", "=", "mod", "abs", "min", "max", "not", "str", "str-concat",
    "str-slice", "len", "contains?", "split", "array", "nth", "count", "slice", "push", "concat", "map", "filter",
    "fold-left", "find", "any?", "all?", "ok", "err", "bind", "map-result", "traverse", "to-dec", "to-num")

  def stdlibGlobals: Globals = Keys.mapOf(builtinNames.map(n => n -> (Value.Builtin(n): Value)))

  /** defn をグローバルに登録（クロージャは名前付き、環境は空）。 */
  def loadDefs(defs: Vector[CoreDef], g: Globals): Globals =
    defs.foldLeft(g) {
      case (acc, CoreDef.Defn(name, params, _, body, _, _, _)) =>
        acc.updated(name, Value.Closure(params, body, Keys.emptyMap, Some(name)))
      case (acc, _) => acc
    }

  private def sliceBounds(len: Int, start: Double, end: Double): (Int, Int) =
    val lenF = len.toDouble
    val s = if start.isNaN then 0.0 else if start < 0.0 then math.max(lenF + start, 0.0) else math.min(start, lenF)
    val e = if end.isNaN then lenF else if end < 0.0 then math.max(lenF + end, 0.0) else math.min(end, lenF)
    (s.toInt, math.max(e, s).toInt)

  private def codePoints(s: String): Vector[String] =
    s.codePoints.toArray.toVector.map(cp => new String(Character.toChars(cp)))

  private def splitLiteral(s: String, t: String): Vector[String] =
    @tailrec
    def go(from: Int, acc: Vector[String]): Vector[String] =
      s.indexOf(t, from) match
        case -1 => acc :+ s.substring(from)
        case i  => go(i + t.length, acc :+ s.substring(from, i))
    go(0, Vector.empty)

  private def num(v: Value): Either[EvalError, Double] = v match
    case Value.Num(n) => Right(n)
    case _            => Left(rt("number が必要です"))
  private def strV(v: Value): Either[EvalError, String] = v match
    case Value.Str(s) => Right(s)
    case _            => Left(rt("string が必要です"))
  private def arrV(v: Value): Either[EvalError, Vector[Value]] = v match
    case Value.Arr(a) => Right(a)
    case _            => Left(rt("Array が必要です"))
  private def boolV(v: Value): Either[EvalError, Boolean] = v match
    case Value.Bool(b) => Right(b)
    case _             => Left(rt("bool が必要です"))

  private def numPair(args: Vector[Value]): Either[EvalError, (Double, Double)] = (args(0), args(1)) match
    case (Value.Num(a), Value.Num(b)) => Right((a, b))
    case (Value.Dec(_), Value.Dec(_)) => Left(rt("decimal には number 用の演算を適用できません（to-num で変換してください）"))
    case _ => Left(rt("演算の引数は number または decimal の同一型である必要があります"))

  private def decOp(f: (BigInt, BigInt) => Either[String, BigInt], a: BigInt, b: BigInt): Either[EvalError, Value] =
    f(a, b).left.map(rt).map(Value.Dec(_))

  private def arith(name: String, args: Vector[Value]): Either[EvalError, Value] =
    (args(0), args(1)) match
      case (Value.Dec(a), Value.Dec(b)) =>
        name match
          case "+" => decOp(Decimal.add, a, b)
          case "-" => decOp(Decimal.sub, a, b)
          case "*" => decOp(Decimal.mul, a, b)
          case "/" => decOp(Decimal.div, a, b)
          case "<" => Right(Value.Bool(a < b))
          case ">" => Right(Value.Bool(a > b))
          case "<=" => Right(Value.Bool(a <= b))
          case _ => Right(Value.Bool(a >= b))
      case _ =>
        numPair(args).map { (a, b) =>
          name match
            case "+" => Value.Num(a + b)
            case "-" => Value.Num(a - b)
            case "*" => Value.Num(a * b)
            case "/" => Value.Num(a / b)
            case "<" => Value.Bool(a < b)
            case ">" => Value.Bool(a > b)
            case "<=" => Value.Bool(a <= b)
            case _ => Value.Bool(a >= b)
        }

  /** 高階組み込み用: 状態を引き回しながら要素ごとに関数を適用する。 */
  private def mapM(f: Value, xs: Vector[Value], g: Globals, st: EvSt): (Either[EvalError, Vector[Value]], EvSt) =
    @tailrec
    def go(i: Int, acc: Vector[Value], s: EvSt): (Either[EvalError, Vector[Value]], EvSt) =
      if i >= xs.length then (Right(acc), s)
      else
        apply(f, Vector(xs(i)), g, s) match
          case (Left(e), s2)  => (Left(e), s2)
          case (Right(v), s2) => go(i + 1, acc :+ v, s2)
    go(0, Vector.empty, st)

  private def applyBuiltin(name: String, args: Vector[Value], g: Globals, st: EvSt): Out =
    def pure(r: Either[EvalError, Value]): Out = (r, st)
    def hof(arr: Value, f: Value)(k: (Vector[Value], Vector[Value]) => Either[EvalError, Value]): Out =
      arrV(arr) match
        case Left(e) => (Left(e), st)
        case Right(xs) =>
          mapM(f, xs, g, st) match
            case (Left(e), s2)   => (Left(e), s2)
            case (Right(rs), s2) => (k(xs, rs), s2)
    name match
      case "+" | "-" | "*" | "/" | "<" | ">" | "<=" | ">=" => pure(arith(name, args))
      case "to-dec" =>
        pure(args(0) match
          case Value.Num(n) => Decimal.fromNum(n).left.map(rt).map(Value.Dec(_))
          case _            => Left(rt("to-dec は number が必要です")))
      case "to-num" =>
        pure(args(0) match
          case Value.Dec(s) => Right(Value.Num(Decimal.toNum(s)))
          case _            => Left(rt("to-num は decimal が必要です")))
      case "=" => pure(Right(Value.Bool(Values.structuralEqual(args(0), args(1)))))
      case "mod" => pure(for a <- num(args(0)); b <- num(args(1)) yield Value.Num(a % b))
      case "abs" => pure(num(args(0)).map(a => Value.Num(math.abs(a))))
      case "min" =>
        pure(for a <- num(args(0)); b <- num(args(1)) yield Value.Num(if a.isNaN then b else if b.isNaN then a else if a < b then a else b))
      case "max" =>
        pure(for a <- num(args(0)); b <- num(args(1)) yield Value.Num(if a.isNaN then b else if b.isNaN then a else if a > b then a else b))
      case "not" => pure(boolV(args(0)).map(b => Value.Bool(!b)))
      case "str" => pure(Right(Value.Str(Values.print(args(0)))))
      case "str-concat" =>
        pure(args.foldLeft(Right(""): Either[EvalError, String])((acc, a) => acc.flatMap(s => strV(a).map(s + _))).map(Value.Str(_)))
      case "str-slice" =>
        pure(for s <- strV(args(0)); i <- num(args(1)); j <- num(args(2)) yield
          val cps = codePoints(s)
          val (a, b) = sliceBounds(cps.length, i, j)
          Value.Str(cps.slice(a, b).mkString))
      case "len" => pure(strV(args(0)).map(s => Value.Num(s.codePointCount(0, s.length).toDouble)))
      case "contains?" => pure(for s <- strV(args(0)); t <- strV(args(1)) yield Value.Bool(s.contains(t)))
      case "split" =>
        pure(for s <- strV(args(0)); t <- strV(args(1)) yield
          Value.Arr((if t.isEmpty then codePoints(s) else splitLiteral(s, t)).map(Value.Str(_))))
      case "array" => pure(Right(Value.Arr(args)))
      case "nth" =>
        pure(for arr <- arrV(args(0)); i <- num(args(1)) yield
          if i >= 0.0 && i < arr.length.toDouble && i == math.floor(i) then arr(i.toInt) else Value.Nil)
      case "count" => pure(arrV(args(0)).map(a => Value.Num(a.length.toDouble)))
      case "slice" =>
        pure(for arr <- arrV(args(0)); i <- num(args(1)); j <- num(args(2)) yield
          val (a, b) = sliceBounds(arr.length, i, j)
          Value.Arr(arr.slice(a, b)))
      case "push" => pure(arrV(args(0)).map(a => Value.Arr(a :+ args(1))))
      case "concat" => pure(for a <- arrV(args(0)); b <- arrV(args(1)) yield Value.Arr(a ++ b))
      case "map" => hof(args(0), args(1))((_, rs) => Right(Value.Arr(rs)))
      case "filter" =>
        arrV(args(0)) match
          case Left(e) => (Left(e), st)
          case Right(xs) =>
            @tailrec
            def go(i: Int, acc: Vector[Value], s: EvSt): Out =
              if i >= xs.length then (Right(Value.Arr(acc)), s)
              else
                apply(args(1), Vector(xs(i)), g, s) match
                  case (Left(e), s2) => (Left(e), s2)
                  case (Right(r), s2) =>
                    boolV(r) match
                      case Left(e)      => (Left(e), s2)
                      case Right(true)  => go(i + 1, acc :+ xs(i), s2)
                      case Right(false) => go(i + 1, acc, s2)
            go(0, Vector.empty, st)
      case "fold-left" =>
        arrV(args(0)) match
          case Left(e) => (Left(e), st)
          case Right(xs) =>
            @tailrec
            def go(i: Int, acc: Value, s: EvSt): Out =
              if i >= xs.length then (Right(acc), s)
              else
                apply(args(2), Vector(acc, xs(i)), g, s) match
                  case (Left(e), s2)  => (Left(e), s2)
                  case (Right(v), s2) => go(i + 1, v, s2)
            go(0, args(1), st)
      case "find" | "any?" | "all?" =>
        arrV(args(0)) match
          case Left(e) => (Left(e), st)
          case Right(xs) =>
            @tailrec
            def go(i: Int, s: EvSt): Out =
              if i >= xs.length then
                (Right(name match
                  case "find" => Value.Nil
                  case "any?" => Value.Bool(false)
                  case _      => Value.Bool(true)), s)
              else
                apply(args(1), Vector(xs(i)), g, s) match
                  case (Left(e), s2) => (Left(e), s2)
                  case (Right(r), s2) =>
                    boolV(r) match
                      case Left(e) => (Left(e), s2)
                      case Right(b) =>
                        name match
                          case "find" => if b then (Right(xs(i)), s2) else go(i + 1, s2)
                          case "any?" => if b then (Right(Value.Bool(true)), s2) else go(i + 1, s2)
                          case _      => if !b then (Right(Value.Bool(false)), s2) else go(i + 1, s2)
            go(0, st)
      case "ok" => pure(Right(Value.Ok(args(0))))
      case "err" => pure(Right(Value.Err(args(0))))
      case "bind" =>
        args(0) match
          case Value.Ok(v) => apply(args(1), Vector(v), g, st)
          case other       => pure(Right(other))
      case "map-result" =>
        args(0) match
          case Value.Ok(v) =>
            apply(args(1), Vector(v), g, st) match
              case (Right(r), s2) => (Right(Value.Ok(r)), s2)
              case other          => other
          case other => pure(Right(other))
      case "traverse" =>
        arrV(args(0)) match
          case Left(e) => (Left(e), st)
          case Right(xs) =>
            @tailrec
            def go(i: Int, acc: Vector[Value], s: EvSt): Out =
              if i >= xs.length then (Right(Value.Ok(Value.Arr(acc))), s)
              else
                apply(args(1), Vector(xs(i)), g, s) match
                  case (Left(e), s2)           => (Left(e), s2)
                  case (Right(r: Value.Err), s2) => (Right(r), s2)
                  case (Right(Value.Ok(v)), s2) => go(i + 1, acc :+ v, s2)
                  case (Right(other), s2)       => go(i + 1, acc :+ other, s2)
            go(0, Vector.empty, st)
      case other => pure(Left(EvalError.Internal(s"未知の組み込み関数: $other")))

  /** 関数値を引数に適用する（クロージャ・組み込み・モック host ハンドラ）。 */
  def apply(f: Value, args: Vector[Value], g: Globals, st: EvSt): Out = f match
    case Value.Builtin(name) => applyBuiltin(name, args, g, st)
    case Value.HostMock(effect, default) =>
      (Right(default), st.copy(hostLog = st.hostLog :+ HostCall(effect, args)))
    case c: Value.Closure =>
      if c.params.length != args.length then
        (Left(rt(s"引数の数が一致しません: '${c.name.getOrElse("anonymous")}' は ${c.params.length} 引数")), st)
      else if c.name.isDefined && st.depth + 1 > MaxCallDepth then (Left(depthExceeded), st)
      else
        val st0 = if c.name.isDefined then st.copy(depth = st.depth + 1) else st
        val st1 = c.name.fold(st0)(n => st0.copy(calls = st0.calls.updated(n, st0.calls.getOrElse(n, 0) + 1)))
        val env: Env = c.env ++ c.params.map(_.name).zip(args)
        val (r, st2) = evalCore(c.body, env, g, st1)
        (r, st2.copy(depth = st.depth))
    case _ => (Left(rt("関数ではない値を呼び出しました")), st)

  private def depthExceeded: EvalError = EvalError.Internal(s"再帰深さの上限 $MaxCallDepth を超えました（§8.5）")

  /** 式のネスト上限（言語仕様外の安全網。名前なし関数の再帰で JVM スタックを使い切らないため）。 */
  private val MaxNest: Int = 1000000

  /** §8.5: 深さ = 非末尾位置で活性中の名前付き関数（defn）の数。末尾呼び出しは同じ活性化を引き継ぐ（JS バックエンドと同じ数え方）。 */
  def evalCore(e: Core, env: Env, g: Globals, st: EvSt): Out =
    if st.nest + 1 > MaxNest then (Left(depthExceeded), st)
    else
      val (r, st2) = loop(e, env, g, st.copy(nest = st.nest + 1), false)
      (r, st2.copy(depth = st.depth, nest = st.nest))

  private def evalAll(es: Vector[Core], env: Env, g: Globals, st: EvSt): (Either[EvalError, Vector[Value]], EvSt) =
    @tailrec
    def go(i: Int, acc: Vector[Value], s: EvSt): (Either[EvalError, Vector[Value]], EvSt) =
      if i >= es.length then (Right(acc), s)
      else
        evalCore(es(i), env, g, s) match
          case (Left(e), s2)  => (Left(e), s2)
          case (Right(v), s2) => go(i + 1, acc :+ v, s2)
    go(0, Vector.empty, st)

  private def matchValue(p: CPat, v: Value, binds: Map[String, Value]): Option[Map[String, Value]] = p match
    case _: CPat.Wildcard => Some(binds)
    case CPat.Var(name, _) => Some(binds.updated(name, v))
    case CPat.Lit(lit, _) => if Values.structuralEqual(lit, v) then Some(binds) else None
    case CPat.Or(ps, _) => ps.iterator.flatMap(sub => matchValue(sub, v, Map.empty)).nextOption().map(binds ++ _)
    case CPat.Obj(fields, _) =>
      v match
        case Value.Obj(o) =>
          fields.foldLeft(Option(binds)) { case (acc, (n, sub)) =>
            acc.flatMap(b => o.get(n).flatMap(fv => matchValue(sub, fv, b)))
          }
        case _ => None
    case CPat.Arr(els, _) =>
      v match
        case Value.Arr(a) if a.length == els.length =>
          els.zip(a).foldLeft(Option(binds)) { case (acc, (el, av)) => acc.flatMap(b => matchValue(el, av, b)) }
        case _ => None

  /** 末尾位置の式はループで評価する（§8.5: proper tail call はフレームを消費しない）。 */
  @tailrec
  private def loop(cur: Core, env: Env, g: Globals, st: EvSt, entered: Boolean): Out = cur match
    case Core.Lit(v, _) => (Right(v), st)
    case Core.Var(name, _) =>
      env.get(name).orElse(g.get(name)) match
        case Some(v) => (Right(v), st)
        case None    => (Left(rt(s"未束縛のシンボルです: '$name'")), st)
    case Core.Lam(params, _, body, _, _) => (Right(Value.Closure(params, body, env, None)), st)
    case Core.App(f, args, _) =>
      evalCore(f, env, g, st) match
        case (Left(e), s1) => (Left(e), s1)
        case (Right(fv), s1) =>
          evalAll(args, env, g, s1) match
            case (Left(e), s2) => (Left(e), s2)
            case (Right(argv), s2) =>
              fv match
                case c: Value.Closure =>
                  if c.params.length != argv.length then
                    (Left(rt(s"引数の数が一致しません: '${c.name.getOrElse("anonymous")}' は ${c.params.length} 引数")), s2)
                  else
                    val counts = c.name.isDefined && !entered
                    if counts && s2.depth + 1 > MaxCallDepth then (Left(depthExceeded), s2)
                    else
                      val s2d = if counts then s2.copy(depth = s2.depth + 1) else s2
                      val s3 = c.name.fold(s2d)(n => s2d.copy(calls = s2d.calls.updated(n, s2d.calls.getOrElse(n, 0) + 1)))
                      loop(c.body, c.env ++ c.params.map(_.name).zip(argv), g, s3, entered || c.name.isDefined)
                case other => apply(other, argv, g, s2)
    case Core.Let(name, rhs, body, _) =>
      evalCore(rhs, env, g, st) match
        case (Left(e), s1)  => (Left(e), s1)
        case (Right(v), s1) => loop(body, env.updated(name, v), g, s1, entered)
    case Core.If(c, t, el, _) =>
      evalCore(c, env, g, st) match
        case (Left(e), s1)               => (Left(e), s1)
        case (Right(Value.Bool(true)), s1)  => loop(t, env, g, s1, entered)
        case (Right(Value.Bool(false)), s1) => loop(el, env, g, s1, entered)
        case (Right(_), s1)              => (Left(rt("if の条件式は bool でなければなりません")), s1)
    case Core.Match(s, arms, _) =>
      evalCore(s, env, g, st) match
        case (Left(e), s1) => (Left(e), s1)
        case (Right(sv), s1) =>
          arms.iterator.flatMap(a => matchValue(a.pattern, sv, Map.empty).map(b => (a.body, b))).nextOption() match
            case Some((body, binds)) => loop(body, env ++ binds, g, s1, entered)
            case None                => (Left(rt("match がどのアームにも合致しませんでした")), s1)
    case Core.Obj(fields, _) =>
      evalAll(fields.map(_._2), env, g, st) match
        case (Left(e), s1)   => (Left(e), s1)
        case (Right(vs), s1) => (Right(Value.Obj(Keys.mapOf(fields.map(_._1).zip(vs)))), s1)
    case Core.Field(o, name, _) =>
      evalCore(o, env, g, st) match
        case (Left(e), s1) => (Left(e), s1)
        case (Right(Value.Obj(fs)), s1) =>
          (fs.get(name).toRight(rt(s"フィールド '$name' が存在しません")), s1)
        case (Right(_), s1) => (Left(rt(s"フィールド '$name' を obj 以外から取り出そうとしました")), s1)
    case Core.Do(binds, body, _) =>
      @tailrec
      def go(i: Int, vars: Env, s: EvSt): Either[Out, (Env, EvSt)] =
        if i >= binds.length then Right((vars, s))
        else
          val b = binds(i)
          evalCore(b.expr, env ++ vars, g, s) match
            case (Left(e), s2)       => Left((Left(e), s2))
            case (Right(v: Value.Err), s2) => Left((Right(v), s2))
            case (Right(v), s2) =>
              val bound = v match
                case Value.Ok(inner) => inner
                case other           => other
              go(i + 1, if b.name == "_" then vars else vars.updated(b.name, bound), s2)
      go(0, Keys.emptyMap, st) match
        case Left(out)         => out
        case Right((vars, s1)) => loop(body, env ++ vars, g, s1, entered)
    case Core.EffectCall(host, effect, args, _) =>
      env.get(host).orElse(g.get(host)) match
        case None =>
          (Left(rt(s"host '$host' が束縛されていません（defn! の第1引数として host を渡してください §12.6）")), st)
        case Some(Value.Obj(fs)) =>
          fs.get(effect) match
            case None => (Left(rt(s"host にエフェクト '$effect' のハンドラがありません")), st)
            case Some(handler) =>
              evalAll(args, env, g, st) match
                case (Left(e), s1)    => (Left(e), s1)
                case (Right(argv), s1) => apply(handler, argv, g, s1)
        case Some(_) => (Left(rt(s"host は obj である必要があります: '$host'")), st)
    case Core.Error(message, _) => (Left(rt(message)), st)

  // ---------- 例の実行 ----------

  final case class ExampleResult(index: Int, pass: Boolean, actual: Value, expected: Value)

  def runExamples(defs: Vector[CoreDef], g: Globals, st: EvSt): (Either[EvalError, Vector[ExampleResult]], EvSt) =
    val examples = defs.collect { case e: CoreDef.Example => e }
    @tailrec
    def go(i: Int, acc: Vector[ExampleResult], s: EvSt): (Either[EvalError, Vector[ExampleResult]], EvSt) =
      if i >= examples.length then (Right(acc), s)
      else
        val ex = examples(i)
        evalCore(ex.actual, Keys.emptyMap, g, s) match
          case (Left(e), s1) => (Left(e), s1)
          case (Right(a), s1) =>
            evalCore(ex.expected, Keys.emptyMap, g, s1) match
              case (Left(e), s2) => (Left(e), s2)
              case (Right(x), s2) => go(i + 1, acc :+ ExampleResult(i, Values.structuralEqual(a, x), a, x), s2)
    go(0, Vector.empty, st)
