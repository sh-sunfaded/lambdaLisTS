package lists.lexer

import scala.annotation.tailrec

import lists.diag.{Diagnostic, Span}

/** 字句解析（§2）。ミュータブル状態を持たず、位置とトークン列を値として持ち回る。 */
object Lexer:

  final case class Result(tokens: Vector[Token], diagnostics: Vector[Diagnostic], trailing: Trivia)

  /** BOM を除去し CRLF を LF に正規化する（§2.1）。 */
  def normalizeSource(src: String): String =
    val s = if src.startsWith("﻿") then src.drop(1) else src
    if s.contains("\r\n") then s.replace("\r\n", "\n") else s

  private def isSymbolStart(c: Int): Boolean =
    (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'
  private def isDigit(c: Int): Boolean = c >= '0' && c <= '9'
  private def isSymbolChar(c: Int): Boolean =
    isSymbolStart(c) || isDigit(c) || c == '-' || c == '?'
  private def isHex(c: Int): Boolean =
    isDigit(c) || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')

  private def utf8Len(cp: Int): Int =
    if cp < 0x80 then 1 else if cp < 0x800 then 2 else if cp < 0x10000 then 3 else 4

  /** 走査中の不変状態。 */
  private final case class St(
      pos: Int,
      toks: Vector[Token],
      diags: Vector[Diagnostic],
      pending: Vector[Comment]
  )

  private final class Ctx(val cps: Array[Int], val file: String):
    val n: Int = cps.length
    /** i 番目のコードポイントの手前までの UTF-8 バイト数。 */
    val byteOff: Array[Int] = cps.scanLeft(0)((acc, c) => acc + utf8Len(c))
    /** i 番目のコードポイントの手前の (line, col)。 */
    val lineCol: Array[(Int, Int)] = cps.scanLeft((1, 1)) { case ((l, c), cp) =>
      if cp == '\n' then (l + 1, 1) else (l, c + 1)
    }
    def at(i: Int): Int = if i >= 0 && i < n then cps(i) else -1
    def slice(a: Int, b: Int): String = new String(cps, a, b - a)
    def span(a: Int, b: Int): Span =
      val (l, c) = lineCol(a)
      Span(file, byteOff(a), byteOff(b), l, c)

  def tokenize(src: String, file: String): Result =
    val text = normalizeSource(src)
    val ctx = Ctx(text.codePoints().toArray, file)
    val end = run(ctx, St(0, Vector.empty, Vector.empty, Vector.empty))
    Result(end.toks, end.diags, Trivia(end.pending))

  private def emit(ctx: Ctx, st: St, kind: TokenKind, a: Int, b: Int, v: Option[TokenValue], next: Int): St =
    val tok = Token(kind, ctx.slice(a, b), v, Trivia(st.pending), ctx.span(a, b))
    st.copy(pos = next, toks = st.toks :+ tok, pending = Vector.empty)

  private def emitError(ctx: Ctx, st: St, a: Int, b: Int, message: String): St =
    val d = Diagnostic.parseError(ctx.span(a, b), message)
    emit(ctx, st.copy(diags = st.diags :+ d), TokenKind.Error, a, b, None, b)

  @tailrec
  private def run(ctx: Ctx, st: St): St =
    if st.pos >= ctx.n then st
    else
      val c = ctx.at(st.pos)
      val c2 = ctx.at(st.pos + 1)
      val p = st.pos
      val next: St =
        if c == ' ' || c == '\t' || c == '\n' || c == '\r' then st.copy(pos = p + 1)
        else if c == ';' then lexComment(ctx, st)
        else if c == '(' then emit(ctx, st, TokenKind.OpenParen, p, p + 1, None, p + 1)
        else if c == ')' then emit(ctx, st, TokenKind.CloseParen, p, p + 1, None, p + 1)
        else if c == '[' then emit(ctx, st, TokenKind.OpenBracket, p, p + 1, None, p + 1)
        else if c == ']' then emit(ctx, st, TokenKind.CloseBracket, p, p + 1, None, p + 1)
        else if c == '{' then emit(ctx, st, TokenKind.OpenBrace, p, p + 1, None, p + 1)
        else if c == '}' then emit(ctx, st, TokenKind.CloseBrace, p, p + 1, None, p + 1)
        else if c == '"' then lexString(ctx, st)
        else if isDigit(c) || (c == '-' && isDigit(c2)) then lexNumber(ctx, st)
        else if c == ':' && isSymbolStart(c2) then lexKeyword(ctx, st)
        else
          lexPunct(ctx, st) match
            case Some(s) => s
            case None =>
              if isSymbolStart(c) then lexSymbol(ctx, st)
              else emitError(ctx, st, p, p + 1, s"不正な文字です: '${new String(Character.toChars(c))}'")
      run(ctx, next)

  private def lexComment(ctx: Ctx, st: St): St =
    @tailrec def endOf(i: Int): Int = if i < ctx.n && ctx.at(i) != '\n' then endOf(i + 1) else i
    val e = endOf(st.pos)
    val cm = Comment(ctx.slice(st.pos, e), ctx.span(st.pos, e))
    st.copy(pos = e, pending = st.pending :+ cm)

  private def lexPunct(ctx: Ctx, st: St): Option[St] =
    val p = st.pos
    val c = ctx.at(p)
    val c2 = ctx.at(p + 1)
    val two: Option[Punct] =
      if c == '<' && c2 == '=' then Some(Punct.Le)
      else if c == '>' && c2 == '=' then Some(Punct.Ge)
      else if c == '=' && c2 == '>' then Some(Punct.FatArrow)
      else if c == '-' && c2 == '>' then Some(Punct.Arrow)
      else None
    two match
      case Some(pu) => Some(emit(ctx, st, TokenKind.Punct, p, p + 2, Some(TokenValue.P(pu)), p + 2))
      case None =>
        val one: Option[Punct] =
          if c == ':' then Some(Punct.Colon)
          else if c == '+' then Some(Punct.Plus)
          else if c == '-' then Some(Punct.Minus)
          else if c == '*' then Some(Punct.Star)
          else if c == '/' then Some(Punct.Slash)
          else if c == '<' then Some(Punct.Lt)
          else if c == '>' then Some(Punct.Gt)
          else if c == '=' then Some(Punct.Eq)
          else None
        one.map(pu => emit(ctx, st, TokenKind.Punct, p, p + 1, Some(TokenValue.P(pu)), p + 1))

  @tailrec
  private def skipWhile(ctx: Ctx, i: Int)(pred: Int => Boolean): Int =
    if i < ctx.n && pred(ctx.at(i)) then skipWhile(ctx, i + 1)(pred) else i

  private def lexNumber(ctx: Ctx, st: St): St =
    val start = st.pos
    val afterSign = if ctx.at(start) == '-' then start + 1 else start
    val intEnd = skipWhile(ctx, afterSign)(isDigit)
    val fracEnd =
      if ctx.at(intEnd) == '.' && isDigit(ctx.at(intEnd + 1)) then skipWhile(ctx, intEnd + 1)(isDigit)
      else intEnd
    val expEnd =
      if ctx.at(fracEnd) == 'e' || ctx.at(fracEnd) == 'E' then
        val k0 = fracEnd + 1
        val k = if ctx.at(k0) == '+' || ctx.at(k0) == '-' then k0 + 1 else k0
        if isDigit(ctx.at(k)) then skipWhile(ctx, k)(isDigit) else fracEnd
      else fracEnd
    if ctx.at(expEnd) == 'd' && !(isSymbolChar(ctx.at(expEnd + 1)) || ctx.at(expEnd + 1) == '!') then
      val text = ctx.slice(start, expEnd)
      emit(ctx, st, TokenKind.Dec, start, expEnd + 1, Some(TokenValue.Dec(text)), expEnd + 1)
    else
      val text = ctx.slice(start, expEnd)
      scala.util.Try(text.toDouble).toOption match
        case Some(v) => emit(ctx, st, TokenKind.Number, start, expEnd, Some(TokenValue.Num(v)), expEnd)
        case None    => emitError(ctx, st, start, expEnd, "不正な数値です")

  private def lexKeyword(ctx: Ctx, st: St): St =
    val start = st.pos
    val e = skipWhile(ctx, start + 1)(isSymbolChar)
    emit(ctx, st, TokenKind.Keyword, start, e, Some(TokenValue.Keyword(ctx.slice(start + 1, e))), e)

  private val UnclosedString = "文字列リテラルが閉じていません"

  private def lexString(ctx: Ctx, st: St): St =
    val start = st.pos
    @tailrec
    def loop(i: Int, acc: Vector[Int]): St =
      val c = ctx.at(i)
      if i >= ctx.n || c == '\n' then emitError(ctx, st, start, i, UnclosedString)
      else if c == '"' then
        emit(ctx, st, TokenKind.Str, start, i + 1, Some(TokenValue.Str(new String(acc.toArray, 0, acc.length))), i + 1)
      else if c == '\\' then
        val j = i + 1
        val e = ctx.at(j)
        if j >= ctx.n || e == '\n' then emitError(ctx, st, start, j, UnclosedString)
        else if e == 'u' then
          val hexCps = (j + 1 until math.min(j + 5, ctx.n)).map(ctx.at)
          val hexStr = new String(hexCps.toArray, 0, hexCps.length)
          if hexCps.length == 4 && hexCps.forall(isHex) then
            val code = Integer.parseInt(hexStr, 16)
            val endPos = j + 5
            if code >= 0xD800 && code <= 0xDFFF then
              emitError(ctx, st, start, endPos, s"無効なエスケープシーケンスです: \\u$hexStr")
            else loop(endPos, acc :+ code)
          else emitError(ctx, st, start, j + 1, "\\u エスケープには4桁の16進数が必要です")
        else
          val k = j + 1
          if e == '"' then loop(k, acc :+ '"'.toInt)
          else if e == '\\' then loop(k, acc :+ '\\'.toInt)
          else if e == 'n' then loop(k, acc :+ '\n'.toInt)
          else if e == 't' then loop(k, acc :+ '\t'.toInt)
          else if e == 'r' then loop(k, acc :+ '\r'.toInt)
          else
            emitError(ctx, st, start, k, s"無効なエスケープシーケンスです: \\${new String(Character.toChars(e))}")
      else loop(i + 1, acc :+ c)
    loop(start + 1, Vector.empty)

  private def lexSymbol(ctx: Ctx, st: St): St =
    val start = st.pos
    val firstEnd = skipWhile(ctx, start)(isSymbolChar)
    val first = ctx.slice(start, firstEnd)
    // ドット連結: name.seg.seg
    @tailrec
    def dots(i: Int, segs: Vector[String]): (Int, Vector[String]) =
      if ctx.at(i) == '.' && isSymbolStart(ctx.at(i + 1)) then
        val e = skipWhile(ctx, i + 1)(isSymbolChar)
        dots(e, segs :+ ctx.slice(i + 1, e))
      else (i, segs)
    val (afterDots, segments) = dots(firstEnd, Vector(first))
    val dotted = segments.length > 1
    if ctx.at(afterDots) == '!' then
      if dotted then
        emitError(ctx, st, start, afterDots + 1, "ドットシンボルの末尾に '!' は使用できません")
      else if ctx.at(afterDots + 1) == '.' then
        emitError(ctx, st, start, afterDots + 2, "'!' を含むシンボルをドットで連結することはできません")
      else
        emit(ctx, st, TokenKind.Symbol, start, afterDots + 1, Some(TokenValue.Sym(first, effect = true)), afterDots + 1)
    else if dotted then
      emit(ctx, st, TokenKind.DottedSymbol, start, afterDots, Some(TokenValue.Dotted(segments)), afterDots)
    else if first == "nil" then emit(ctx, st, TokenKind.Nil, start, afterDots, None, afterDots)
    else if first == "true" || first == "false" then
      emit(ctx, st, TokenKind.Bool, start, afterDots, Some(TokenValue.Bool(first == "true")), afterDots)
    else emit(ctx, st, TokenKind.Symbol, start, afterDots, Some(TokenValue.Sym(first, effect = false)), afterDots)
