package lists.eval

import lists.ast.*
import lists.util.Decimal

/** serde_json 互換の JSON 文字列生成（キーは常にソート、f64 は ryu 風）。 */
object RustJson:
  def str(s: String): String = Types.jsonString(s)

  def obj(kvs: (String, String)*): String =
    kvs.sortBy(_._1)(using Keys.codePointOrdering).map { case (k, v) => str(k) + ":" + v }.mkString("{", ",", "}")

  def arr(xs: Iterable[String]): String = xs.mkString("[", ",", "]")

  def int(n: Long): String = n.toString

  def uint(n: Long): String = java.lang.Long.toUnsignedString(n)

  def num(d: Double): String =
    if d.isNaN || d.isInfinity then "null"
    else if d == 0.0 then (if 1.0 / d < 0 then "-0.0" else "0.0")
    else
      val bd = new java.math.BigDecimal(java.lang.Double.toString(d)).stripTrailingZeros
      val a = d.abs
      if a >= 1e16 || a < 1e-5 then
        val digits = bd.unscaledValue.abs.toString
        val exp = digits.length - 1 - bd.scale
        val mant = if digits.length > 1 then digits.take(1) + "." + digits.drop(1) else digits
        (if d < 0 then "-" else "") + mant + "e" + exp.toString
      else
        val p = bd.toPlainString
        if p.contains('.') then p else p + ".0"

  /** ujson 値をキーソート済みの compact JSON にする（整数値は小数点なし）。 */
  def sorted(v: ujson.Value): String = v match
    case ujson.Null    => "null"
    case ujson.Bool(b) => b.toString
    case ujson.Str(s)  => str(s)
    case ujson.Num(d)  => if d.isWhole && d.abs < 1e15 then d.toLong.toString else num(d)
    case ujson.Arr(xs) => arr(xs.map(sorted))
    case o: ujson.Obj  => obj(o.obj.toVector.map { case (k, x) => k -> sorted(x) }*)

  /** 診断配列を Rust の構造体シリアライズと同じ形（フィールド宣言順、data のみキーソート）で出力する。 */
  def diagnosticsDeclared(ds: ujson.Value): String = ds match
    case ujson.Arr(xs) => arr(xs.map(declared))
    case other         => sorted(other)

  private def declared(d: ujson.Value): String = d match
    case o: ujson.Obj =>
      o.obj.toVector.map { case (k, v) => str(k) + ":" + (if k == "data" then sorted(v) else ujson.write(v)) }.mkString("{", ",", "}")
    case other => ujson.write(other)

  /** バックエンド出力と同じ JSON 形（Ok/Err は {tag,value}、Dec は {tag:"Dec",value}）。 */
  def value(v: Value): String = v match
    case Value.Num(n)  => num(n)
    case Value.Dec(s)  => obj("tag" -> str("Dec"), "value" -> str(Decimal.fmt(s)))
    case Value.Str(s)  => str(s)
    case Value.Bool(b) => b.toString
    case Value.Nil     => "null"
    case Value.Arr(xs) => arr(xs.map(value))
    case Value.Obj(m)  => obj(m.toVector.map { case (k, x) => k -> value(x) }*)
    case Value.Ok(x)   => obj("tag" -> str("Ok"), "value" -> value(x))
    case Value.Err(x)  => obj("tag" -> str("Err"), "value" -> value(x))
    case _             => str("<fn>")
