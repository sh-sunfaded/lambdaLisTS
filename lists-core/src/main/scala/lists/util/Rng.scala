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
