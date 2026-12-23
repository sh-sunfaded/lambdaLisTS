package lists.util

/** 決定的 PRNG（splitmix64）。状態を値として持ち、乱数と次状態を返す。 */
final case class Rng(state: Long):
  def nextU64: (Long, Rng) =
    val s = state + 0x9e3779b97f4a7c15L
    val z1 = (s ^ (s >>> 30)) * 0xbf58476d1ce4e5b9L
    val z2 = (z1 ^ (z1 >>> 27)) * 0x94d049bb133111ebL
    (z2 ^ (z2 >>> 31), Rng(s))

  def nextF64: (Double, Rng) =
    val (u, r) = nextU64
    ((u >>> 11).toDouble / (1L << 53).toDouble, r)

  /** [lo, hi] の整数（hi <= lo なら lo）。 */
  def genRange(lo: Long, hi: Long): (Long, Rng) =
    if hi <= lo then (lo, this)
    else
      val (u, r) = nextU64
      (lo + java.lang.Long.remainderUnsigned(u, hi - lo + 1), r)

  def genBool: (Boolean, Rng) =
    val (u, r) = nextU64
    ((u & 1L) == 1L, r)

object Rng:
  val DefaultSeed: Long = 0x5eed1a7c2b219d4fL

  /** シードの唯一の表記（§10.5）: `0x` に続く 1〜16 桁の 16 進数（大小文字不問）。 */
  def parseSeed(s: String): Option[Long] =
    val hex = "0123456789abcdefABCDEF"
    if !s.startsWith("0x") then None
    else
      val digits = s.substring(2)
      if digits.isEmpty || digits.length > 16 || !digits.forall(c => hex.indexOf(c.toInt) >= 0) then None
      else Some(java.lang.Long.parseUnsignedLong(digits, 16))

  /** シードの出力表記: `0x` + 大文字 16 桁（DEFAULT_SEED と同じ形）。 */
  def formatSeed(seed: Long): String = "0x" + String.format("%016X", java.lang.Long.valueOf(seed))
