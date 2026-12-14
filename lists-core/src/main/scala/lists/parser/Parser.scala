package lists.parser

import scala.annotation.tailrec

import lists.ast.*
import lists.diag.{Diagnostic, Patch, Span, Wr}
import lists.lexer.{Lexer, Punct, Token, TokenKind, TokenValue, Trivia}

/** S 式パーサ（§3、ベストエフォート回復 §9.4）。
  * 第1段で括弧構造（Raw）を読み、第2段でフォーム毎に AST を構築する。診断の順序は
  * 「字句 → 構造読み取り → 構築」の順で決定的。
  */
object Parser:

  private val TopHeads = Set("defn", "defn!", "type", "effect", "import", "export", "prop", "example")
  private val SpecialHeads = Set("let", "if", "when", "cond", "and", "or", "match", "do", "obj", "fn")
  private val Reserved = Set(
    "defn", "defn!", "fn", "let", "if", "when", "cond", "and", "or", "match", "do", "obj",
    "type", "effect", "prop", "forall", "example", "import", "export", "Array", "union",
    "Result", "Option"
  )
  private val Operators = Set("+", "-", "*", "/", "<", ">", "<=", ">=", "=")

  private def isReserved(s: String): Boolean = Reserved.contains(s)

  // ---- 第1段: 括弧構造 ----

  enum Raw:
    case Atom(t: Token)
    case Lst(items: Vector[Raw], close: Option[Token], span: Span, trivia: Trivia, bracket: Boolean)
    case Err(t: Token)

  import Raw.*

  private def rawSpan(r: Raw): Span = r match
    case Atom(t)                 => t.span
    case Err(t)                  => t.span
    case Lst(_, _, span, _, _)   => span

  private def asAtom(r: Raw): Option[Token] = r match
    case Atom(t) => Some(t)
    case _       => None

  private def isSym(t: Token): Boolean = t.kind == TokenKind.Symbol
  private def isPunct(t: Token, s: String): Boolean = t.kind == TokenKind.Punct && t.text == s

  private final case class Rd[+A](value: A, pos: Int, diags: Vector[Diagnostic])

  private final class Reader(tokens: Vector[Token]):
    private def isTopHead(i: Int): Boolean =
      tokens.lift(i).exists(t => isSym(t) && TopHeads.contains(t.text))

    def readAll: (Vector[Raw], Vector[Diagnostic]) =
      @tailrec
      def loop(pos: Int, acc: Vector[Raw], ds: Vector[Diagnostic]): (Vector[Raw], Vector[Diagnostic]) =
        tokens.lift(pos) match
          case None => (acc, ds)
          case Some(t) =>
            val r = readRaw(t, pos)
            loop(r.pos, acc :+ r.value, ds ++ r.diags)
      loop(0, Vector.empty, Vector.empty)

    private def readRaw(t: Token, pos: Int): Rd[Raw] =
      t.kind match
        case TokenKind.Error => Rd(Err(t), pos + 1, Vector.empty)
        case TokenKind.OpenBrace =>
          val d = Diagnostic.parseError(t.span, "'{' は予約されており使用できません (§3.2)")
          // Rust 実装と同様、開き '{' 自身も数えて対応する '}' まで読み飛ばす
          Rd(Err(t), skipBalanced(pos), Vector(d))
        case TokenKind.CloseBrace =>
          Rd(Err(t), pos + 1, Vector(Diagnostic.parseError(t.span, "対応する '{' がありません")))
        case TokenKind.OpenParen | TokenKind.OpenBracket => readList(t, pos)
        case TokenKind.CloseParen | TokenKind.CloseBracket =>
          Rd(Err(t), pos + 1, Vector(Diagnostic.parseError(t.span, s"対応する開き括弧がありません: '${t.text}'")))
        case _ => Rd(Atom(t), pos + 1, Vector.empty)

    /** pos の '{' から対応する '}' の直後まで（なければ末尾）。 */
    private def skipBalanced(pos: Int): Int =
      @tailrec
      def go(i: Int, depth: Int): Int =
        tokens.lift(i) match
          case None => i
          case Some(u) =>
            val d1 = if u.kind == TokenKind.OpenBrace then depth + 1 else depth
            if u.kind == TokenKind.CloseBrace then
              if d1 == 1 then i + 1 else go(i + 1, d1 - 1)
            else go(i + 1, d1)
      go(pos, 0)

    private def readList(open: Token, pos0: Int): Rd[Raw] =
      @tailrec
      def loop(pos: Int, items: Vector[Raw], ds: Vector[Diagnostic]): (Vector[Raw], Option[Token], Int, Vector[Diagnostic]) =
        tokens.lift(pos) match
          case None =>
            val d = Diagnostic.parseError(open.span, s"括弧が閉じていません: '${open.text}' が閉じられていません")
            (items, None, pos, ds :+ d)
          case Some(t) if t.kind == TokenKind.CloseParen || t.kind == TokenKind.CloseBracket =>
            (items, Some(t), pos + 1, ds)
          case Some(t) if t.kind == TokenKind.OpenParen && isTopHead(pos + 1) =>
            val d = Diagnostic.parseError(
              open.span,
              "括弧が閉じていません: 次のトップレベルフォームの直前で強制クローズしました (§9.4)"
            )
            (items, None, pos, ds :+ d)
          case Some(t) =>
            val r = readRaw(t, pos)
            loop(r.pos, items :+ r.value, ds ++ r.diags)
      val (items, close, endPos, ds) = loop(pos0 + 1, Vector.empty, Vector.empty)
      val endOff = close match
        case Some(c) => c.span.end
        case None    => items.lastOption.map(r => rawSpan(r).end).getOrElse(open.span.end)
      val span = Span(open.span.file, open.span.start, endOff, open.span.line, open.span.col)
      Rd(Lst(items, close, span, open.trivia, open.kind == TokenKind.OpenBracket), endPos, ds)

  // ---- 第2段: AST 構築 ----

  private def typeError(msg: String, span: Span, trivia: Trivia): TypeExpr =
    TypeExpr.ErrorT(msg, trivia, span)
  private def exprError(msg: String, span: Span, trivia: Trivia): Expr = Expr.Error(msg, trivia, span)
  private def errNode(msg: String, l: Lst): Expr = exprError(msg, l.span, l.trivia)

  private def err(span: Span, message: String): Wr[Unit] = Wr.tell(Diagnostic.parseError(span, message))
  private def errData(span: Span, message: String, data: ujson.Value): Wr[Unit] =
    Wr.tell(Diagnostic.errorData(lists.diag.DiagKind.ParseError, span, message, data))

  private def strOf(t: Token): String = t.value match
    case Some(TokenValue.Str(s)) => s
    case _                       => ""

  def parseProgram(lex: Lexer.Result): (Program, Vector[Diagnostic]) =
    val (raws, readDiags) = Reader(lex.tokens).readAll
    val built = Wr.traverse(raws)(buildTopForm)
    val span = (lex.tokens.headOption, lex.tokens.lastOption) match
      case (Some(f), Some(l)) => Span(f.span.file, f.span.start, l.span.end, f.span.line, f.span.col)
      case _                  => Span("", 0, 0, 1, 1)
    val program = Program(built.value, lex.trailing, Trivia.empty, span)
    (program, lex.diagnostics ++ readDiags ++ built.diags)

  def parseSource(src: String, file: String): (Program, Vector[Diagnostic]) =
    parseProgram(Lexer.tokenize(src, file))

  def parseExpr(src: String, file: String): (Option[Expr], Vector[Diagnostic]) =
    val lex = Lexer.tokenize(src, file)
    val (raws, readDiags) = Reader(lex.tokens).readAll
    raws.headOption match
      case None => (None, lex.diagnostics ++ readDiags)
      case Some(r) =>
        val w = buildExpr(r)
        (Some(w.value), lex.diagnostics ++ readDiags ++ w.diags)

  private def buildTopForm(raw: Raw): Wr[TopForm] = raw match
    case Err(t) => Wr.pure(TopForm.Error("不正なトークンです", t.trivia, t.span))
    case Atom(t) =>
      err(t.span, "トップレベルには (...) フォームが必要です").map(_ => TopForm.Error("フォームではありません", t.trivia, t.span))
    case l: Lst =>
      if l.items.isEmpty then
        err(l.span, "空のフォームです").map(_ => TopForm.Error("空のフォームです", l.trivia, l.span))
      else
        val args = l.items.drop(1)
        l.items.headOption.flatMap(asAtom).filter(isSym) match
          case None =>
            err(l.span, "トップレベルフォームの先頭はシンボルでなければなりません")
              .map(_ => TopForm.Error("先頭がシンボルではありません", l.trivia, l.span))
          case Some(head) =>
            head.text match
              case "import"  => buildImport(l, args)
              case "export"  => buildExport(l, args)
              case "type"    => buildTypeDef(l, args)
              case "effect"  => buildEffectDef(l, args)
              case "defn" | "defn!" => buildDefn(l, head, args)
              case "prop"    => buildProp(l, args)
              case "example" => buildExample(l, args)
              case other =>
                err(head.span, s"不明なトップレベルフォームです: '$other'")
                  .map(_ => TopForm.Error(s"不明なフォーム: $other", l.trivia, l.span))

  private def peekName(args: Vector[Raw]): String =
    args.headOption.flatMap(asAtom) match
      case Some(t) if isSym(t) => t.text
      case _                   => "?"

  private def buildImport(l: Lst, args: Vector[Raw]): Wr[TopForm] =
    val shape = "import は (import \"path\" (name*)) の形です"
    val pathW: Wr[String] = args.headOption.flatMap(asAtom) match
      case Some(t) if t.kind == TokenKind.Str => Wr.pure(strOf(t))
      case _                                  => err(l.span, shape).map(_ => "")
    val namesW: Wr[Vector[String]] = args.lift(1) match
      case Some(Lst(items, _, _, _, _)) =>
        Wr.traverse(items) { item =>
          asAtom(item) match
            case Some(t) if isSym(t) => Wr.pure(Vector(t.text))
            case Some(t) if isPunct(t, "*") =>
              err(t.span, "import のワイルドカード '*' は禁止されています (§3.8)").map(_ => Vector.empty[String])
            case _ =>
              err(rawSpan(item), "import の名前はシンボルでなければなりません").map(_ => Vector.empty[String])
        }.map(_.flatten)
      case _ => err(l.span, shape).map(_ => Vector.empty[String])
    for
      path <- pathW
      names <- namesW
      _ <- if args.length != 2 then err(l.span, "import の引数が不正です") else Wr.pure(())
    yield TopForm.Import(path, names, l.trivia, l.span)

  private def buildExport(l: Lst, args: Vector[Raw]): Wr[TopForm] =
    Wr.traverse(args) { item =>
      asAtom(item) match
        case Some(t) if isSym(t) =>
          val w = if isReserved(t.text) then err(t.span, s"予約語 '${t.text}' は export できません") else Wr.pure(())
          w.map(_ => Vector(t.text))
        case _ => err(rawSpan(item), "export の引数はシンボルでなければなりません").map(_ => Vector.empty[String])
    }.map(ns => TopForm.Export(ns.flatten, l.trivia, l.span))

  private def buildTypeDef(l: Lst, args: Vector[Raw]): Wr[TopForm] =
    val name = peekName(args)
    val shape = "type は (type Name TypeExpr) の形です"
    val headW: Wr[Unit] = args.headOption.flatMap(asAtom) match
      case Some(t) if isSym(t) =>
        for
          _ <- if args.length != 2 then err(l.span, shape) else Wr.pure(())
          _ <- if isReserved(t.text) then err(t.span, s"予約語 '${t.text}' は型名に使えません") else Wr.pure(())
        yield ()
      case _ => err(l.span, shape)
    for
      _ <- headW
      ty <- args.lift(1) match
        case Some(t) => buildType(t)
        case None    => Wr.pure(typeError("型がありません", l.span, l.trivia))
    yield TopForm.TypeDef(name, ty, l.trivia, l.span)

  private def buildEffectDef(l: Lst, args: Vector[Raw]): Wr[TopForm] =
    val name = args.headOption.flatMap(asAtom) match
      case Some(t) if isSym(t) => t.text
      case _                   => ""
    for
      _ <- if args.length != 3 || name.isEmpty then err(l.span, "effect は (effect name : TypeExpr) の形です") else Wr.pure(())
      _ <- if !args.lift(1).flatMap(asAtom).exists(t => isPunct(t, ":")) then err(l.span, "effect には ':' が必要です") else Wr.pure(())
      ty <- args.lift(2) match
        case Some(t) => buildType(t)
        case None    => Wr.pure(typeError("型がありません", l.span, l.trivia))
    yield TopForm.EffectDef(name, ty, l.trivia, l.span)

  /** 先頭から連続する非空リスト（param）を読み、残りの添字を返す。 */
  private def buildParams(args: Vector[Raw], from: Int): Wr[(Vector[Param], Int)] =
    @tailrec
    def idxEnd(i: Int, acc: Vector[Raw]): (Vector[Raw], Int) =
      args.lift(i) match
        case Some(Lst(items, _, _, _, _)) if items.isEmpty => idxEnd(i + 1, acc)
        case Some(r: Lst)                                   => idxEnd(i + 1, acc :+ r)
        case _                                              => (acc, i)
    val (rawParams, end) = idxEnd(from, Vector.empty)
    Wr.traverse(rawParams)(buildParam).map(ps => (ps, end))

  private def buildDefn(l: Lst, head: Token, args: Vector[Raw]): Wr[TopForm] =
    val effectful = head.text == "defn!"
    val nameStart: (Wr[String], Int) = args.headOption.flatMap(asAtom) match
      case Some(t) if isSym(t) =>
        val w = if isReserved(t.text) then err(t.span, s"予約語 '${t.text}' は定義名に使えません") else Wr.pure(())
        (w.map(_ => t.text), 1)
      case _ => (err(l.span, "defn には名前が必要です").map(_ => ""), 0)
    val (nameW, start) = nameStart
    def failure(name: String, params: Vector[Param], ret: TypeExpr, msg: String): TopForm =
      TopForm.Defn(effectful, name, params, ret, exprError("本体がありません", l.span, l.trivia), l.trivia, l.span)
    for
      name <- nameW
      pe <- buildParams(args, start)
      (params, i0) = pe
      res <-
        if !args.lift(i0).flatMap(asAtom).exists(t => isPunct(t, ":")) then
          errData(
            l.span,
            "defn には ':' と戻り値の型が必要です",
            ujson.Obj("expected" -> "':' Type body", "actual" -> "missing")
          ).map(_ => failure(name, params, typeError("':' と型がありません", l.span, l.trivia), ""))
        else
          val i1 = i0 + 1
          if i1 >= args.length then
            err(l.span, "defn には戻り値の型が必要です")
              .map(_ => failure(name, params, typeError("型がありません", l.span, l.trivia), ""))
          else
            buildType(args(i1)).flatMap { ret =>
              val i2 = i1 + 1
              if i2 >= args.length then
                err(l.span, "defn には本体が必要です").map(_ => failure(name, params, ret, ""))
              else
                for
                  body <- buildExpr(args(i2))
                  _ <- if i2 + 1 < args.length then err(l.span, "defn の引数が多すぎます") else Wr.pure(())
                yield TopForm.Defn(effectful, name, params, ret, body, l.trivia, l.span)
            }
    yield res

  private def buildProp(l: Lst, args: Vector[Raw]): Wr[TopForm] =
    val nameW: Wr[String] = args.headOption.flatMap(asAtom) match
      case Some(t) if t.kind == TokenKind.Str => Wr.pure(strOf(t))
      case _ =>
        err(l.span, "prop は (prop \"name\" (forall [param*] expr)) の形です").map(_ => "")
    val forall: Option[Lst] = args.lift(1) match
      case Some(fa @ Lst(items, _, _, _, _))
          if items.headOption.exists {
            case Atom(t) => isSym(t) && t.text == "forall"
            case _       => false
          } =>
        Some(fa)
      case _ => None
    val defaultBody: Expr = exprError("本体がありません", l.span, l.trivia)
    val restW: Wr[(Vector[Param], Expr)] = forall match
      case Some(fa) =>
        val faArgs = fa.items.drop(1)
        val paramsW: Wr[Vector[Param]] = faArgs.headOption match
          case Some(Lst(items, _, _, _, _)) =>
            Wr.traverse(items.filterNot { case Lst(is, _, _, _, _) => is.isEmpty; case _ => false })(buildParam)
          case _ => err(l.span, "forall には [param*] の量化子ベクタが必要です").map(_ => Vector.empty[Param])
        val bodyW: Wr[Expr] = faArgs.lift(1) match
          case Some(b) => buildExpr(b)
          case None    => err(l.span, "forall には本体が必要です").map(_ => defaultBody)
        for
          ps <- paramsW
          b <- bodyW
        yield (ps, b)
      case None =>
        err(l.span, "prop の第2引数は (forall [param*] expr) でなければなりません")
          .map(_ => (Vector.empty[Param], defaultBody))
    for
      name <- nameW
      rest <- restW
      _ <- if args.length != 2 then err(l.span, "prop の引数が不正です") else Wr.pure(())
    yield TopForm.Prop(name, rest._1, rest._2, l.trivia, l.span)

  private def buildExample(l: Lst, args: Vector[Raw]): Wr[TopForm] =
    val arrowOk = args.lift(1).flatMap(asAtom).exists(t => isPunct(t, "=>"))
    for
      _ <-
        if args.length != 3 || !arrowOk then
          errData(
            l.span,
            "example は (example expr => expr) の形です",
            ujson.Obj("expected" -> "expr '=>' expr", "actual" -> args.length)
          )
        else Wr.pure(())
      actual <- args.headOption match
        case Some(a) => buildExpr(a)
        case None    => Wr.pure(exprError("左辺がありません", l.span, l.trivia))
      expected <- args.lift(2) match
        case Some(e) => buildExpr(e)
        case None    => Wr.pure(exprError("右辺がありません", l.span, l.trivia))
    yield TopForm.Example(actual, expected, l.trivia, l.span)

  private def buildParam(raw: Raw): Wr[Param] =
    val ok: Option[Wr[Param]] = raw match
      case l @ Lst(items, _, _, _, _) if items.length == 3 =>
        (asAtom(items(0)), asAtom(items(1))) match
          case (Some(n), Some(c)) if isSym(n) && isPunct(c, ":") =>
            val w = if isReserved(n.text) then err(n.span, s"予約語 '${n.text}' は仮引数名に使えません") else Wr.pure(())
            Some(for
              _ <- w
              ty <- buildType(items(2))
            yield Param(n.text, ty, l.trivia, l.span))
          case _ => None
      case _ => None
    ok.getOrElse {
      val span = rawSpan(raw)
      err(span, "param は (name : Type) の形です").map { _ =>
        Param("", typeError("不正な param です", span, Trivia.empty), Trivia.empty, span)
      }
    }

  private def lstFields2(l: Lst): Boolean = l.items.length == 2

  private def buildType(raw: Raw): Wr[TypeExpr] = raw match
    case Err(t) => Wr.pure(typeError("不正なトークンです", t.span, t.trivia))
    case Atom(t) =>
      t.kind match
        case TokenKind.Nil => Wr.pure(TypeExpr.PrimT(Prim.Nil, t.trivia, t.span))
        case TokenKind.Symbol =>
          t.text match
            case "number"  => Wr.pure(TypeExpr.PrimT(Prim.Number, t.trivia, t.span))
            case "decimal" => Wr.pure(TypeExpr.PrimT(Prim.Dec, t.trivia, t.span))
            case "string"  => Wr.pure(TypeExpr.PrimT(Prim.Str, t.trivia, t.span))
            case "bool"    => Wr.pure(TypeExpr.PrimT(Prim.Bool, t.trivia, t.span))
            case s if isReserved(s) =>
              val m = s"予約語 '$s' は型名として使えません"
              err(t.span, m).map(_ => typeError(m, t.span, t.trivia))
            case s => Wr.pure(TypeExpr.Alias(s, t.trivia, t.span))
        case _ =>
          val m = s"トークン '${t.text}' は型になれません"
          err(t.span, m).map(_ => typeError(m, t.span, t.trivia))
    case l: Lst =>
      if l.close.isEmpty then Wr.pure(typeError("括弧が閉じていません", l.span, l.trivia))
      else if l.items.isEmpty then
        err(l.span, "空の型フォームです").map(_ => typeError("空の型フォームです", l.span, l.trivia))
      else
        val args = l.items.drop(1)
        l.items.headOption.flatMap(asAtom).filter(isSym) match
          case None =>
            err(l.span, "型フォームの先頭はシンボルでなければなりません")
              .map(_ => typeError("型フォームの先頭はシンボルではありません", l.span, l.trivia))
          case Some(head) => buildTypeForm(l, head, args)

  private def arity(l: Lst, args: Vector[Raw], n: Int, msg: String): Wr[Unit] =
    if args.length != n then errData(l.span, msg, ujson.Obj("expected" -> n, "actual" -> args.length))
    else Wr.pure(())

  private def buildTypeForm(l: Lst, head: Token, args: Vector[Raw]): Wr[TypeExpr] =
    head.text match
      case "Array" =>
        for
          _ <- arity(l, args, 1, "Array は (Array T) の形です")
          el <- args.headOption match
            case Some(a) => buildType(a)
            case None    => Wr.pure(typeError("要素型がありません", l.span, l.trivia))
        yield TypeExpr.ArrayT(el, l.trivia, l.span)
      case "union" =>
        for
          _ <- if args.isEmpty then err(l.span, "union には1つ以上の型が必要です") else Wr.pure(())
          ms <- Wr.traverse(args)(buildType)
        yield TypeExpr.UnionT(ms, l.trivia, l.span)
      case "obj" =>
        Wr.traverse(args)(buildTypeField).map(fs => TypeExpr.ObjT(fs.flatten, l.trivia, l.span))
      case "Result" =>
        for
          _ <- arity(l, args, 2, "Result は (Result T E) の形です")
          ok <- args.headOption match
            case Some(a) => buildType(a)
            case None    => Wr.pure(typeError("Ok 型がありません", l.span, l.trivia))
          er <- args.lift(1) match
            case Some(e) => buildType(e)
            case None    => Wr.pure(typeError("Err 型がありません", l.span, l.trivia))
        yield TypeExpr.ResultT(ok, er, l.trivia, l.span)
      case "Option" =>
        for
          _ <- arity(l, args, 1, "Option は (Option T) の形です")
          t <- args.headOption match
            case Some(a) => buildType(a)
            case None    => Wr.pure(typeError("要素型がありません", l.span, l.trivia))
        yield TypeExpr.UnionT(
          Vector(t, TypeExpr.PrimT(Prim.Nil, l.trivia, l.span)),
          l.trivia,
          l.span
        )
      case "fn" =>
        val noRet = (ps: Vector[Param]) =>
          TypeExpr.FnT(ps, typeError("戻り値の型がありません", l.span, l.trivia), l.trivia, l.span)
        buildParams(args, 0).flatMap { case (params, i0) =>
          if !args.lift(i0).flatMap(asAtom).exists(t => isPunct(t, ":")) then
            err(l.span, "fn 型には ':' と戻り値の型が必要です").map(_ => noRet(params))
          else if i0 + 1 >= args.length then
            err(l.span, "fn 型には戻り値の型が必要です").map(_ => noRet(params))
          else buildType(args(i0 + 1)).map(ret => TypeExpr.FnT(params, ret, l.trivia, l.span))
        }
      case name =>
        val msg =
          if isReserved(name) then s"予約語 '$name' は型コンストラクタとして不正です"
          else s"不明な型コンストラクタです: '$name'"
        err(head.span, msg).map(_ => typeError(s"不明な型コンストラクタ: $name", l.span, l.trivia))

  private def buildTypeField(f: Raw): Wr[Vector[TypeField]] =
    val parsed: Option[Wr[Vector[TypeField]]] = f match
      case fl @ Lst(items, _, _, _, _) =>
        val fieldForm: Option[Wr[Vector[TypeField]]] =
          if items.length == 3 then
            (asAtom(items(0)), asAtom(items(1))) match
              case (Some(n), Some(c)) if isSym(n) && isPunct(c, ":") =>
                Some(buildType(items(2)).map(ty => Vector(TypeField.Field(n.text, ty, fl.trivia, fl.span))))
              case _ => None
          else None
        fieldForm.orElse {
          if items.length == 2 then
            (asAtom(items(0)), asAtom(items(1))) match
              case (Some(n), Some(v)) if isSym(n) && v.kind == TokenKind.Str =>
                Some(Wr.pure(Vector(TypeField.Tag(n.text, strOf(v), fl.trivia, fl.span))))
              case _ => None
          else None
        }
      case _ => None
    parsed.getOrElse(
      err(rawSpan(f), "obj のフィールドは (name : Type) または (name \"tag\") の形です").map(_ => Vector.empty[TypeField])
    )

  // ---- 式 ----

  private def buildExprs(args: Vector[Raw]): Wr[Vector[Expr]] = Wr.traverse(args)(buildExpr)

  private def buildExpr(raw: Raw): Wr[Expr] = raw match
    case Err(t)  => Wr.pure(exprError("不正なトークンです", t.span, t.trivia))
    case Atom(t) => buildAtom(t)
    case l: Lst =>
      if l.close.isEmpty then Wr.pure(exprError("括弧が閉じていません", l.span, l.trivia))
      else if l.items.isEmpty then
        err(l.span, "空のフォームです").map(_ => exprError("空のフォームです", l.span, l.trivia))
      else
        val args = l.items.drop(1)
        val headAtom = l.items.headOption.flatMap(asAtom)
        headAtom match
          case Some(t) if isPunct(t, "->") =>
            if args.length < 2 then
              errData(
                l.span,
                "'->' には2つ以上の式が必要です",
                ujson.Obj("expected" -> "2+", "actual" -> args.length)
              ).map(_ => errNode("-> の引数が不足しています", l))
            else buildExprs(args).map(es => Expr.Pipe(es, l.trivia, l.span))
          case Some(t) if t.kind == TokenKind.Punct && Operators.contains(t.text) =>
            buildExprs(args).map(es => Expr.App(t.text, false, es, l.trivia, l.span))
          case Some(t) if isSym(t) =>
            val name = t.text
            if SpecialHeads.contains(name) then buildSpecial(name, l, args)
            else if isReserved(name) then
              err(t.span, s"予約語 '$name' は式として使用できません")
                .map(_ => exprError(s"予約語 '$name' は使えません", l.span, l.trivia))
            else buildExprs(args).map(es => Expr.App(name, name.endsWith("!"), es, l.trivia, l.span))
          case _ =>
            err(l.span, "フォームの先頭はシンボルでなければなりません")
              .map(_ => errNode("先頭がシンボルではありません", l))

  private def lit(t: Token, v: LitValue): Wr[Expr] = Wr.pure(Expr.Lit(v, t.trivia, t.span))

  private def buildAtom(t: Token): Wr[Expr] =
    t.kind match
      case TokenKind.Number =>
        lit(t, LitValue.Num(t.value match { case Some(TokenValue.Num(v)) => v; case _ => 0.0 }))
      case TokenKind.Dec =>
        lit(t, LitValue.Dec(t.value match { case Some(TokenValue.Dec(s)) => s; case _ => "0" }))
      case TokenKind.Str => lit(t, LitValue.Str(strOf(t)))
      case TokenKind.Bool =>
        lit(t, LitValue.Bool(t.value match { case Some(TokenValue.Bool(b)) => b; case _ => false }))
      case TokenKind.Nil => lit(t, LitValue.Nil)
      case TokenKind.DottedSymbol =>
        val parts = t.value match
          case Some(TokenValue.Dotted(ps)) => ps
          case _                           => t.text.split('.').toVector
        Wr.pure(Expr.FieldAccess(parts, t.trivia, t.span))
      case TokenKind.Symbol =>
        if isReserved(t.text) then
          err(t.span, s"予約語 '${t.text}' は式として使用できません")
            .map(_ => exprError(s"予約語 '${t.text}' は使えません", t.span, t.trivia))
        else Wr.pure(Expr.Sym(t.text, t.text.endsWith("!"), t.trivia, t.span))
      case _ =>
        val m = s"トークン '${t.text}' は式になれません"
        err(t.span, m).map(_ => exprError(m, t.span, t.trivia))

  private def buildSpecial(name: String, l: Lst, args: Vector[Raw]): Wr[Expr] =
    name match
      case "let" =>
        def bad: Wr[Expr] =
          errData(
            l.span,
            "let は (let [bind*] body) の形です",
            ujson.Obj("expected" -> "[bind*] body", "actual" -> args.length)
          ).map(_ => errNode("let の構文が不正です", l))
        if args.length != 2 then bad
        else
          args(0) match
            case vec @ Lst(items, _, _, _, _) =>
              val oddW = if items.length % 2 != 0 then err(vec.span, "let の bind は [name expr] のペアでなければなりません") else Wr.pure(())
              val pairs = items.grouped(2).filter(_.length == 2).toVector
              val bindsW = Wr.traverse(pairs) { p =>
                asAtom(p(0)) match
                  case Some(t) if isSym(t) =>
                    val rW = if isReserved(t.text) then err(t.span, s"予約語 '${t.text}' は束縛名に使えません") else Wr.pure(())
                    for
                      _ <- rW
                      e <- buildExpr(p(1))
                    yield Vector(Bind(t.text, e, t.trivia, t.span.to(e.span)))
                  case _ =>
                    err(rawSpan(p(0)), "let の bind 名はシンボルでなければなりません").map(_ => Vector.empty[Bind])
              }.map(_.flatten)
              for
                _ <- oddW
                binds <- bindsW
                body <- buildExpr(args(1))
              yield Expr.Let(binds, body, l.trivia, l.span)
            case _ => bad
      case "if" =>
        if args.length != 3 then
          errData(l.span, "if は (if cond then else) の形です", ujson.Obj("expected" -> 3, "actual" -> args.length))
            .map(_ => errNode("if の引数が不正です", l))
        else
          for
            c <- buildExpr(args(0))
            t <- buildExpr(args(1))
            e <- buildExpr(args(2))
          yield Expr.If(c, t, e, l.trivia, l.span)
      case "when" =>
        if args.length != 2 then
          errData(l.span, "when は (when cond body) の形です", ujson.Obj("expected" -> 2, "actual" -> args.length))
            .map(_ => errNode("when の引数が不正です", l))
        else
          for
            c <- buildExpr(args(0))
            b <- buildExpr(args(1))
          yield Expr.When(c, b, l.trivia, l.span)
      case "and" | "or" =>
        if args.length != 2 then
          errData(
            l.span,
            s"$name は ($name a b) の形です",
            ujson.Obj("expected" -> 2, "actual" -> args.length)
          ).map(_ => errNode(s"$name の引数が不正です", l))
        else
          for
            a <- buildExpr(args(0))
            b <- buildExpr(args(1))
          yield (if name == "and" then Expr.And(a, b, l.trivia, l.span) else Expr.Or(a, b, l.trivia, l.span))
      case "cond" => buildCond(l, args)
      case "match" =>
        if args.length < 2 then
          errData(
            l.span,
            "match は (match scrutinee arm+) の形です",
            ujson.Obj("expected" -> "scrutinee + arm", "actual" -> args.length)
          ).map(_ => errNode("match の引数が不正です", l))
        else
          for
            s <- buildExpr(args(0))
            arms <- Wr.traverse(args.drop(1)) {
              case arm @ Lst(items, _, _, _, _) if items.length == 2 =>
                for
                  p <- buildPattern(items(0))
                  b <- buildExpr(items(1))
                yield Vector(MatchArm(p, b, arm.trivia, arm.span))
              case a =>
                err(rawSpan(a), "match のアームは [pattern expr] の形です").map(_ => Vector.empty[MatchArm])
            }.map(_.flatten)
          yield Expr.Match(s, arms, l.trivia, l.span)
      case "do" =>
        if args.isEmpty then err(l.span, "do には本体が必要です").map(_ => errNode("do に本体がありません", l))
        else
          for
            binds <- Wr.traverse(args.dropRight(1)) {
              case bl @ Lst(items, _, _, _, true) if items.length == 2 && items.headOption.flatMap(asAtom).exists(isSym) =>
                val t = items.headOption.flatMap(asAtom).fold(Token(TokenKind.Error, "", None, Trivia.empty, bl.span))(identity)
                val rW = if isReserved(t.text) then err(t.span, s"予約語 '${t.text}' は束縛名に使えません") else Wr.pure(())
                for
                  _ <- rW
                  e <- buildExpr(items(1))
                yield DoBind(t.text, e, bl.trivia, bl.span)
              case other =>
                buildExpr(other).map(e => DoBind("_", e, Trivia.empty, rawSpan(other)))
            }
            body <- buildExpr(args.lastOption.getOrElse(args(0)))
          yield Expr.Do(binds, body, l.trivia, l.span)
      case "obj" =>
        Wr.traverse(args) {
          case fl @ Lst(items, _, _, _, _) if items.length == 2 =>
            asAtom(items(0)) match
              case Some(t) if isSym(t) =>
                buildExpr(items(1)).map(e => Vector(ObjField(t.text, e, fl.trivia, fl.span)))
              case _ =>
                err(fl.span, "obj のフィールドは (name expr) の形です").map(_ => Vector.empty[ObjField])
          case f =>
            err(rawSpan(f), "obj のフィールドは (name expr) の形です").map(_ => Vector.empty[ObjField])
        }.map(fs => Expr.Obj(fs.flatten, l.trivia, l.span))
      case "fn" =>
        buildParams(args, 0).flatMap { case (params, i0) =>
          if !args.lift(i0).flatMap(asAtom).exists(t => isPunct(t, ":")) then
            err(l.span, "fn には ':' と戻り値の型、本体が必要です").map(_ => errNode("fn の構文が不正です", l))
          else if i0 + 1 >= args.length then
            err(l.span, "fn には戻り値の型が必要です").map(_ => errNode("fn の戻り値の型がありません", l))
          else
            buildType(args(i0 + 1)).flatMap { ret =>
              if i0 + 2 >= args.length then
                err(l.span, "fn には本体が必要です").map(_ => errNode("fn の本体がありません", l))
              else buildExpr(args(i0 + 2)).map(b => Expr.Fn(params, ret, b, l.trivia, l.span))
            }
        }
      case other => Wr.pure(errNode(s"未対応の特殊フォーム: $other", l))

  private def buildCond(l: Lst, args: Vector[Raw]): Wr[Expr] =
    if args.isEmpty then err(l.span, "cond にはアームが必要です").map(_ => errNode("cond にアームがありません", l))
    else
      val last = args.length - 1
      val armsW: Wr[Vector[Either[Expr, CondArm]]] = Wr.traverseIndexed(args) { (armRaw, i) =>
        armRaw match
          case arm @ Lst(items, _, _, _, _) if items.length == 2 =>
            val isElse = i == last && asAtom(items(0)).exists(t => t.kind == TokenKind.Keyword && t.text == ":else")
            if isElse then buildExpr(items(1)).map(e => Vector[Either[Expr, CondArm]](Left(e)))
            else
              for
                c <- buildExpr(items(0))
                b <- buildExpr(items(1))
              yield Vector[Either[Expr, CondArm]](Right(CondArm(c, b, arm.trivia, arm.span)))
          case a =>
            err(rawSpan(a), "cond のアームは [cond expr] の形です").map(_ => Vector.empty[Either[Expr, CondArm]])
      }.map(_.flatten)
      armsW.flatMap { entries =>
        val arms = entries.collect { case Right(a) => a }
        val elseOpt = entries.collectFirst { case Left(e) => e }
        elseOpt match
          case Some(e) => Wr.pure(Expr.Cond(arms, e, l.trivia, l.span))
          case None =>
            Wr.tell(
              Diagnostic(
                lists.diag.DiagKind.ParseError,
                lists.diag.Severity.Error,
                l.span,
                "cond の最後のアームは [:else expr] でなければなりません（網羅性のため §3.5）",
                None,
                Some(Patch.Insert("arms", "[:else nil]"))
              )
            ).map(_ => Expr.Cond(arms, exprError("[:else ...] がありません", l.span, l.trivia), l.trivia, l.span))
      }

  // ---- パターン ----

  private def buildPattern(raw: Raw): Wr[Pat] = raw match
    case Err(t) => Wr.pure(Pat.Wildcard(t.trivia, t.span))
    case Atom(t) =>
      def plit(v: LitValue): Wr[Pat] = Wr.pure(Pat.Lit(v, t.trivia, t.span))
      t.kind match
        case TokenKind.Symbol =>
          if t.text == "_" then Wr.pure(Pat.Wildcard(t.trivia, t.span))
          else if isReserved(t.text) then
            err(t.span, s"予約語 '${t.text}' はパターンに使えません").map(_ => Pat.Wildcard(t.trivia, t.span))
          else Wr.pure(Pat.Var(t.text, t.trivia, t.span))
        case TokenKind.Number =>
          plit(LitValue.Num(t.value match { case Some(TokenValue.Num(v)) => v; case _ => 0.0 }))
        case TokenKind.Dec =>
          plit(LitValue.Dec(t.value match { case Some(TokenValue.Dec(s)) => s; case _ => "0" }))
        case TokenKind.Str => plit(LitValue.Str(strOf(t)))
        case TokenKind.Bool =>
          plit(LitValue.Bool(t.value match { case Some(TokenValue.Bool(b)) => b; case _ => false }))
        case TokenKind.Nil => plit(LitValue.Nil)
        case _ =>
          err(t.span, s"トークン '${t.text}' はパターンになれません").map(_ => Pat.Wildcard(t.trivia, t.span))
    case l: Lst =>
      if l.items.isEmpty then err(l.span, "空のパターンです").map(_ => Pat.Wildcard(l.trivia, l.span))
      else
        val args = l.items.drop(1)
        l.items.headOption.flatMap(asAtom).filter(isSym) match
          case None =>
            err(l.span, "パターンの先頭はシンボルでなければなりません").map(_ => Pat.Wildcard(l.trivia, l.span))
          case Some(head) =>
            head.text match
              case "obj" =>
                Wr.traverse(args) {
                  case fl @ Lst(items, _, _, _, _) if items.length == 2 =>
                    asAtom(items(0)) match
                      case Some(t) if isSym(t) =>
                        buildPattern(items(1)).map(p => Vector(PatField(t.text, p, fl.trivia, fl.span)))
                      case _ =>
                        err(fl.span, "obj パターンのフィールドは (name pattern) の形です")
                          .map(_ => Vector.empty[PatField])
                  case f =>
                    err(rawSpan(f), "obj パターンのフィールドは (name pattern) の形です")
                      .map(_ => Vector.empty[PatField])
                }.map(fs => Pat.Obj(fs.flatten, l.trivia, l.span))
              case "Array" => Wr.traverse(args)(buildPattern).map(es => Pat.Array(es, l.trivia, l.span))
              case "or" =>
                for
                  _ <- if args.isEmpty then err(l.span, "or パターンには1つ以上のパターンが必要です") else Wr.pure(())
                  ps <- Wr.traverse(args)(buildPattern)
                yield Pat.Or(ps, l.trivia, l.span)
              case other =>
                err(head.span, s"不明なパターンです: '$other'").map(_ => Pat.Wildcard(l.trivia, l.span))
