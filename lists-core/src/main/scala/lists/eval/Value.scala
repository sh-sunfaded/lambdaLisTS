package lists.eval

import lists.ast.*
import lists.util.{Decimal, NumFmt}
import scala.collection.immutable.TreeMap
import scala.annotation.tailrec

/** 実行時エラー（§8.6）。 */
sealed trait EvalError:
  def message: String
object EvalError:
  final case class Internal(msg: String) extends EvalError:
    def message: String = s"internal-error: $msg"
  final case class Runtime(msg: String) extends EvalError:
    def message: String = msg

/** モック host が記録したエフェクト呼び出し。 */
final case class HostCall(effect: String, args: Vector[Value])

object Values:
  def ok(v: Value): Value = Value.Ok(v)
  def err(v: Value): Value = Value.Err(v)
  def str(s: String): Value = Value.Str(s)
  def obj(kvs: (String, Value)*): Value = Value.Obj(Keys.mapOf(kvs))
  def tagObj(tag: String): Value = obj("tag" -> Value.Str(tag))

  /** §8.3 構造的等価。NaN は NaN と等しくない。関数は参照等価。 */
  def structuralEqual(a: Value, b: Value): Boolean = (a, b) match
    case (Value.Num(x), Value.Num(y)) => x == y
    case (Value.Str(x), Value.Str(y)) => x == y
    case (Value.Bool(x), Value.Bool(y)) => x == y
    case (Value.Nil, Value.Nil) => true
    case (Value.Dec(x), Value.Dec(y)) => x == y
    case (Value.Arr(xs), Value.Arr(ys)) => xs.length == ys.length && xs.zip(ys).forall((x, y) => structuralEqual(x, y))
    case (Value.Obj(x), Value.Obj(y)) =>
      x.size == y.size && x.forall { case (k, v) => y.get(k).exists(yv => structuralEqual(v, yv)) }
    case (Value.Ok(x), Value.Ok(y)) => structuralEqual(x, y)
    case (Value.Err(x), Value.Err(y)) => structuralEqual(x, y)
    case (x: Value.Closure, y: Value.Closure) => x eq y
    case (x: Value.Builtin, y: Value.Builtin) => x.name == y.name
    case (x: Value.HostMock, y: Value.HostMock) => x eq y
    case _ => false

  /** §11.6 印字規約（print_value）。 */
  def print(v: Value): String = v match
    case Value.Nil => "nil"
    case Value.Str(s) => s
    case Value.Num(n) => NumFmt.print(n)
    case Value.Bool(b) => b.toString
    case Value.Dec(s) => Decimal.fmt(s)
    case Value.Arr(xs) => xs.map(print).mkString("[", " ", "]")
    case Value.Ok(x) => s"(ok ${print(x)})"
    case Value.Err(x) => s"(err ${print(x)})"
    case Value.Obj(fs) => fs.toVector.map((k, x) => s"$k: ${print(x)}").mkString("{", ", ", "}")
    case _: Value.Closure | _: Value.Builtin | _: Value.HostMock => "<fn>"

  /** JSON 表現（REPL の value / example 出力）。Dec は {"tag":"Dec","value":"..."}。 */
  def toJson(v: Value): ujson.Value = v match
    case Value.Nil => ujson.Null
    case Value.Str(s) => ujson.Str(s)
    case Value.Num(n) => if n.isNaN || n.isInfinite then ujson.Null else ujson.Num(n)
    case Value.Bool(b) => ujson.Bool(b)
    case Value.Dec(s) => ujson.Obj("tag" -> "Dec", "value" -> Decimal.fmt(s))
    case Value.Arr(xs) => ujson.Arr.from(xs.map(toJson))
    case Value.Ok(x) => ujson.Obj("tag" -> "Ok", "value" -> toJson(x))
    case Value.Err(x) => ujson.Obj("tag" -> "Err", "value" -> toJson(x))
    case Value.Obj(fs) =>
      val o = ujson.Obj()
      fs.foreach((k, x) => o(k) = toJson(x))
      o
    case _ => ujson.Null
