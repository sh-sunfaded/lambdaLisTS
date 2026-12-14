package lists.util

import java.math.{BigDecimal as JBigDecimal, RoundingMode}

/** decimal（§11）: 固定小数点 SCALE=18。値はスケール済み整数（i128 の範囲に制限）。 */
object Decimal:
  val Scale: Int = 18
  val S: BigInt = BigInt(10).pow(Scale)
  val DecMax: BigInt = (BigInt(1) << 127) - 1
  val DecMin: BigInt = -(BigInt(1) << 127)
  val ErrDivZero: String = "decimal-division-by-zero"
  val ErrOverflow: String = "decimal-overflow"

  private def inRange(x: BigInt): Boolean = x >= DecMin && x <= DecMax

  def add(a: BigInt, b: BigInt): Either[String, BigInt] =
    val r = a + b
    if inRange(r) then Right(r) else Left(ErrOverflow)

  def sub(a: BigInt, b: BigInt): Either[String, BigInt] =
    val r = a - b
    if inRange(r) then Right(r) else Left(ErrOverflow)

  private def signed(neg: Boolean, q: BigInt): Either[String, BigInt] =
    if q > DecMax then Left(ErrOverflow) else Right(if neg then -q else q)

  /** (a*b)/S を round-half-away-from-zero で。 */
  def mul(a: BigInt, b: BigInt): Either[String, BigInt] =
    val p = a.abs * b.abs
    val (q0, r) = p /% S
    val q = if r * 2 >= S then q0 + 1 else q0
    signed((a.signum * b.signum) < 0, q)

  /** (a*S)/b を round-half-away で。b==0 は ErrDivZero。 */
  def div(a: BigInt, b: BigInt): Either[String, BigInt] =
    if b.signum == 0 then Left(ErrDivZero)
    else
      val den = b.abs
      val (q0, r) = (a.abs * S) /% den
      val q = if r * 2 >= den then q0 + 1 else q0
      signed((a.signum * b.signum) < 0, q)

  /** 小数点以下ちょうど Scale 桁で印字（§11.6）。 */
  def fmt(s: BigInt): String =
    val a = s.abs
    val (i, f) = a /% S
    val frac = f.toString
    val pad = "0" * (Scale - frac.length)
    (if s.signum < 0 then "-" else "") + i.toString + "." + pad + frac

  def toNum(s: BigInt): Double =
    new JBigDecimal(s.bigInteger).divide(new JBigDecimal(S.bigInteger), java.math.MathContext.DECIMAL128).doubleValue

  /** `[-]D[.DDD][eE[+-]D]` → スケール済み値（half-away 丸め、範囲外は None）。 */
  def parse(text: String): Option[BigInt] =
    val ok = text.matches("[-+]?[0-9]+(\\.[0-9]*)?([eE][-+]?[0-9]+)?|[-+]?\\.[0-9]+([eE][-+]?[0-9]+)?")
    if !ok then None
    else
      scala.util.Try(new JBigDecimal(text)).toOption.flatMap { bd =>
        val expOk = bd.scale.abs <= 10000 && bd.precision <= 10100
        if !expOk then None
        else
          val scaled = BigInt(bd.setScale(Scale, RoundingMode.HALF_UP).unscaledValue)
          if scaled > DecMax || scaled < -DecMax then None else Some(scaled)
      }

  /** number → decimal。最短往復表記から変換（NaN/Inf・範囲外は ErrOverflow）。 */
  def fromNum(n: Double): Either[String, BigInt] =
    if n.isNaN || n.isInfinite then Left(ErrOverflow)
    else parse(java.lang.Double.toString(n)).toRight(ErrOverflow)
