package lists.backend

import lists.ast.Types

/** Piece 列を JS テキストと source map v3 JSON に変換する（行・列はコードポイント単位）。 */
object SourceMapOut:
  private final case class Seg(genLine: Int, genCol: Int, srcLine: Int, srcCol: Int, name: Option[String])

  private final case class Acc(sb: StringBuilder, line: Int, col: Int, segs: Vector[Seg])

  private val B64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

  private def vlq(n: Int): String =
    val v = if n < 0 then ((-n) << 1) | 1 else n << 1
    @scala.annotation.tailrec
    def go(x: Int, acc: String): String =
      val digit = x & 31
      val rest = x >>> 5
      if rest > 0 then go(rest, acc + B64.charAt(digit | 32).toString) else acc + B64.charAt(digit).toString
    go(v, "")

  def render(pieces: Vector[Piece], outFile: String, sourceFile: String): (String, String) =
    val acc = pieces.foldLeft(Acc(new StringBuilder, 0, 0, Vector.empty)) { (a, p) =>
      p match
        case Piece.Txt(s) =>
          val _ = a.sb.append(s)
          val nl = s.count(_ == '\n')
          if nl == 0 then a.copy(col = a.col + s.codePointCount(0, s.length))
          else
            val tail = s.substring(s.lastIndexOf('\n') + 1)
            a.copy(line = a.line + nl, col = tail.codePointCount(0, tail.length))
        case Piece.Mark(span, name) =>
          val seg = Seg(a.line, a.col, math.max(span.line - 1, 0), math.max(span.col - 1, 0), name)
          // sourcemap crate と同じく、直前トークンと完全に同一なら追加しない
          val dup = a.segs.lastOption.exists(l => l == seg)
          if dup then a else a.copy(segs = a.segs :+ seg)
    }
    val sorted = acc.segs.sortBy(s => (s.genLine, s.genCol))
    val names = sorted.flatMap(_.name).distinct
    val nameIdx = names.zipWithIndex.toMap
    final case class M(out: StringBuilder, curLine: Int, prevCol: Int, prevSrcLine: Int, prevSrcCol: Int, prevName: Int, first: Boolean)
    val m = sorted.foldLeft(M(new StringBuilder, 0, 0, 0, 0, 0, true)) { (m, s) =>
      val lineAdv = s.genLine - m.curLine
      val _ = m.out.append(";" * lineAdv)
      val startOfLine = lineAdv > 0 || m.first
      val prevCol = if lineAdv > 0 then 0 else m.prevCol
      val _ = if !startOfLine then m.out.append(",") else m.out
      val _ = m.out.append(vlq(s.genCol - prevCol)).append(vlq(0)).append(vlq(s.srcLine - m.prevSrcLine)).append(vlq(s.srcCol - m.prevSrcCol))
      val pn = s.name match
        case Some(n) =>
          val i = nameIdx.getOrElse(n, 0)
          val _ = m.out.append(vlq(i - m.prevName))
          i
        case None => m.prevName
      M(m.out, s.genLine, s.genCol, s.srcLine, s.srcCol, pn, false)
    }
    val j = "{\"version\":3,\"file\":" + Types.jsonString(outFile) + ",\"sources\":[" + Types.jsonString(sourceFile) +
      "],\"names\":[" + names.map(Types.jsonString).mkString(",") + "],\"mappings\":" + Types.jsonString(m.out.toString) + "}"
    (acc.sb.toString, j)
