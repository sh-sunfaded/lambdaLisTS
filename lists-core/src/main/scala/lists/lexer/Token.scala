package lists.lexer

import lists.diag.Span

final case class Comment(text: String, span: Span)

/** 先行トリビア（コメント）。フォーマッタがコメントを保持するために使う（§10.3）。 */
final case class Trivia(leading: Vector[Comment])

object Trivia:
  val empty: Trivia = Trivia(Vector.empty)

enum TokenKind:
  case OpenParen, CloseParen, OpenBracket, CloseBracket, OpenBrace, CloseBrace
  case Punct, Number, Dec, Str, Keyword, Symbol, DottedSymbol, Nil, Bool, Error

enum Punct(val text: String):
  case Colon extends Punct(":")
  case Plus extends Punct("+")
  case Minus extends Punct("-")
  case Star extends Punct("*")
  case Slash extends Punct("/")
  case Lt extends Punct("<")
  case Gt extends Punct(">")
  case Le extends Punct("<=")
  case Ge extends Punct(">=")
  case Eq extends Punct("=")
  case Arrow extends Punct("->")
  case FatArrow extends Punct("=>")

enum TokenValue:
  case P(p: Punct)
  case Num(v: Double)
  /** decimal リテラル（接尾辞 d を除いた数字テキスト） */
  case Dec(text: String)
  case Str(v: String)
  case Bool(v: Boolean)
  case Keyword(name: String)
  case Sym(name: String, effect: Boolean)
  case Dotted(parts: Vector[String])

final case class Token(
    kind: TokenKind,
    text: String,
    value: Option[TokenValue],
    trivia: Trivia,
    span: Span
)
