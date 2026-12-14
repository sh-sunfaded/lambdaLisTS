package lists.util

/** number の印字。指数表記なし・-0 は "-0" の最短往復表記。 */
object NumFmt:
  /** 最短往復の 10 進表記（NaN/inf は呼び出し側で扱う）。 */
  def shortest(n: Double): String =
    if n.isNaN then "NaN"
    else if n.isInfinite then (if n > 0 then "inf" else "-inf")
    else if n == 0.0 then (if 1.0 / n < 0 then "-0" else "0")
    else
      val bd = new java.math.BigDecimal(java.lang.Double.toString(n)).stripTrailingZeros
      bd.toPlainString

  /** §11.6 の印字規約（NaN / Infinity / -Infinity）。 */
  def print(n: Double): String =
    if n.isNaN then "NaN"
    else if n.isInfinite then (if n > 0 then "Infinity" else "-Infinity")
    else shortest(n)
