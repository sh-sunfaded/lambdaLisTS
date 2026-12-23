package lists.typeck

import lists.ast.*
import lists.desugar.Desugar
import lists.diag.*
import lists.effect.Effects
import lists.lexer.Lexer
import lists.module.*
import lists.parser.Parser
import scala.collection.immutable.TreeMap

final case class ModuleResult(
    diagnostics: Vector[Diagnostic],
    valueTypes: TreeMap[String, Type],
    typeAliases: TreeMap[String, Type],
    effects: TreeMap[String, Type],
    exports: Vector[String],
    /** defn 名 → 純粋かどうか（import 先の分も含む、§7.2）。 */
    defnPurity: TreeMap[String, Boolean]
)

object ModuleResult:
  val empty: ModuleResult =
    ModuleResult(Vector.empty, Keys.emptyMap, Keys.emptyMap, Keys.emptyMap, Vector.empty, Keys.emptyMap)

/** モジュールキャッシュ（§3.8）: 検査済みモジュール、import スタック（循環検出）、注入 host の束縛。 */
final case class ModuleCache(modules: Map[String, ModuleResult], stack: List[String], hostBindings: Map[String, Type])

object ModuleCache:
  val empty: ModuleCache = ModuleCache(Map.empty, Nil, Map.empty)

/** 検査器の状態。純粋な State モナドで持ち回す。 */
final case class CkSt(
    file: String,
    loader: ModuleLoader,
    cache: ModuleCache,
    diags: Vector[Diagnostic],
    subst: Subst,
    aliases: TreeMap[String, Type],
    values: TreeMap[String, Type],
    effects: TreeMap[String, Type],
    scope: List[Map[String, Type]],
    nextVar: Int,
    predef: Set[String],
    defnPurity: TreeMap[String, Boolean],
    inImpure: Boolean
)

final case class Ck[+A](run: CkSt => (A, CkSt)):
  def map[B](f: A => B): Ck[B] = Ck { s =>
    val (a, s1) = run(s)
    (f(a), s1)
  }
  def flatMap[B](f: A => Ck[B]): Ck[B] = Ck { s =>
    val (a, s1) = run(s)
    f(a).run(s1)
  }
  def withFilter(p: A => Boolean): Ck[A] = this
  def as[B](b: B): Ck[B] = map(_ => b)
  def unit: Ck[Unit] = map(_ => ())

object Ck:
  def pure[A](a: A): Ck[A] = Ck(s => (a, s))
  val get: Ck[CkSt] = Ck(s => (s, s))
  def gets[A](f: CkSt => A): Ck[A] = Ck(s => (f(s), s))
  def modify(f: CkSt => CkSt): Ck[Unit] = Ck(s => ((), f(s)))
  def traverse[A, B](xs: Iterable[A])(f: A => Ck[B]): Ck[Vector[B]] =
    xs.foldLeft(pure(Vector.empty[B]))((acc, a) => acc.flatMap(v => f(a).map(b => v :+ b)))
  def traverseIdx[A, B](xs: Iterable[A])(f: (A, Int) => Ck[B]): Ck[Vector[B]] =
    xs.zipWithIndex.foldLeft(pure(Vector.empty[B])) { case (acc, (a, i)) => acc.flatMap(v => f(a, i).map(b => v :+ b)) }
  def foreach[A](xs: Iterable[A])(f: A => Ck[Unit]): Ck[Unit] =
    xs.foldLeft(pure(()))((acc, a) => acc.flatMap(_ => f(a)))
  def foreachIdx[A](xs: Iterable[A])(f: (A, Int) => Ck[Unit]): Ck[Unit] =
    xs.zipWithIndex.foldLeft(pure(())) { case (acc, (a, i)) => acc.flatMap(_ => f(a, i)) }
  /** 先頭から順に試し、最初に Some を返したものを採用する（副作用は成功まで持続）。 */
  def foldIdx[A, B](xs: Iterable[A], init: B)(f: (B, A, Int) => Ck[B]): Ck[B] =
    xs.zipWithIndex.foldLeft(pure(init)) { case (acc, (a, i)) => acc.flatMap(b => f(b, a, i)) }
  def findFirst[A](xs: Vector[A])(f: A => Ck[Boolean]): Ck[Option[Int]] =
    def go(i: Int): Ck[Option[Int]] =
      if i >= xs.length then pure(None)
      else f(xs(i)).flatMap(ok => if ok then pure(Some(i)) else go(i + 1))
    go(0)

object Checker:
  private val variadic: Map[String, String] = Map("str-concat" -> "string", "array" -> "fresh")

  def initial(file: String, cache: ModuleCache, loader: ModuleLoader): CkSt =
    val hostValues: TreeMap[String, Type] = Keys.mapOf(cache.hostBindings)
    CkSt(file, loader, cache, Vector.empty, Vector.empty, Keys.emptyMap, hostValues, Keys.emptyMap, Nil, 1,
      cache.hostBindings.keySet, Keys.emptyMap, false)

  // ---------- 公開 API ----------

  def checkProgram(defs: Vector[CoreDef], file: String, cache: ModuleCache, loader: ModuleLoader): (ModuleResult, ModuleCache) =
    val (r, st) = run(defs).run(initial(file, cache, loader))
    (r, st.cache)

  /** REPL 用: 検査後の状態も返す（式の型推論に使う）。 */
  def createContext(defs: Vector[CoreDef], file: String, cache: ModuleCache, loader: ModuleLoader): (ModuleResult, CkSt) =
    run(defs).run(initial(file, cache, loader))

  def checkSource(src: String, file: String, cache: ModuleCache, loader: ModuleLoader): (ModuleResult, ModuleCache) =
    val lex = Lexer.tokenize(src, file)
    val parsed = Parser.parseProgram(lex)
    val (program, parseDiags) = parsed
    val ds = Desugar.desugar(program)
    val (res, cache2) = checkProgram(ds.defs, file, cache, loader)
    val typeNames = res.typeAliases.keySet.toSet
    val nameDiags = Names.check(program, typeNames)
    val withFixes = res.diagnostics.map(d => effectFix(src, ds.defs, res, d))
    (res.copy(diagnostics = Diagnostics.normalize(parseDiags ++ ds.diagnostics ++ withFixes ++ nameDiags)), cache2)

  /** §9.3: エフェクト違反の fix を「そのまま貼れる」defn! 版のフォーム全体に差し替える。
    * 直接呼ぶユーザー宣言エフェクトがあり、第1引数が obj でなければ host 引数も先頭に足す（§12.6）。 */
  private def effectFix(src: String, defs: Vector[CoreDef], res: ModuleResult, d: Diagnostic): Diagnostic =
    d.fix match
      case Some(Patch.Replace(path, "defn!")) if d.kind == DiagKind.EffectViolation =>
        defs.collectFirst { case df: CoreDef.Defn if df.path == path && df.pure => df } match
          case None => d.copy(fix = None)
          case Some(df) =>
            val bytes = src.getBytes(java.nio.charset.StandardCharsets.UTF_8)
            val ok = df.span.start >= 0 && df.span.end <= bytes.length && df.span.start < df.span.end
            if !ok then d.copy(fix = None)
            else
              val text = new String(bytes.slice(df.span.start, df.span.end), java.nio.charset.StandardCharsets.UTF_8)
              val head = "^\\(defn(\\s+)([^\\s()\\[\\]]+)".r
              head.findPrefixMatchOf(text) match
                case None => d.copy(fix = None)
                case Some(m) =>
                  val used = Effects.findEffectCalls(df.body).map(_.effect).distinct.filter(res.effects.contains)
                  val firstIsObj = df.params.headOption.exists(pa =>
                    Types.normalizeType(pa.ty, res.typeAliases) match
                      case _: Type.Obj => true
                      case _           => false)
                  val hostParam =
                    if used.isEmpty || firstIsObj then ""
                    else
                      val fields = used.map(e => s"($e : ${Types.printTypeSource(res.effects(e), res.typeAliases)})").mkString(" ")
                      s" (host : (obj $fields))"
                  val rest0 = text.substring(m.end)
                  // 引数なし `()` に host を足すときは空の引数リストを置き換える
                  val rest = if hostParam.nonEmpty && df.params.isEmpty then rest0.replaceFirst("^\\s*\\(\\s*\\)", "") else rest0
                  val tmpl = "(defn!" + m.group(1) + m.group(2) + hostParam + rest
                  d.copy(fix = Some(Patch.Replace(path, tmpl)))
      case _ => d

  def checkFile(path: String, cache: ModuleCache, loader: ModuleLoader): (ModuleResult, ModuleCache) =
    loader.read(path) match
      case Some(src) => checkSource(src, path, cache, loader)
      case None =>
        (ModuleResult.empty.copy(diagnostics = Vector(ModuleDiags.importNotFound(Span(path, 0, 0, 1, 1), path, "(program)"))), cache)

  def typeOfAll(r: ModuleResult): TreeMap[String, String] =
    r.valueTypes.map { case (n, t) =>
      (n, Types.printType(Types.normalizeType(t, r.typeAliases), r.typeAliases))
    }

  // ---------- 状態操作 ----------

  private def diag(kind: DiagKind, span: Span, message: String, data: Option[ujson.Value], fix: Option[Patch], sev: Severity): Ck[Unit] =
    Ck.modify(st => st.copy(diags = st.diags :+ Diagnostic(kind, sev, span, message, data, fix)))

  private def err(kind: DiagKind, span: Span, message: String, data: ujson.Value): Ck[Unit] =
    diag(kind, span, message, Some(data), None, Severity.Error)

  private val fresh: Ck[Type] = Ck(st => (Type.Var(st.nextVar), st.copy(nextVar = st.nextVar + 1)))

  private def prune(t: Type): Ck[Type] = Ck.gets(st => Unify.prune(t, st.subst))
  private def applyS(t: Type): Ck[Type] = Ck.gets(st => Unify.applySubst(t, st.subst))

  private def unifyC(a: Type, b: Type): Ck[Boolean] = Ck { st =>
    Unify.unify(a, b, st.subst, st.aliases) match
      case Some((_, s2)) => (true, st.copy(subst = s2))
      case None          => (false, st)
  }

  private def withFrame[A](frame: Map[String, Type])(body: Ck[A]): Ck[A] =
    for
      _ <- Ck.modify(st => st.copy(scope = frame :: st.scope))
      a <- body
      _ <- Ck.modify(st => st.copy(scope = st.scope.drop(1)))
    yield a

  private def p(base: String, segs: String*): String = AstPath(base, segs*)

  private def typeMismatch(span: Span, path: String, expected: Type, actual: Type): Ck[Unit] =
    for
      st <- Ck.get
      expT = Unify.applySubst(expected, st.subst)
      exp = Types.printType(expT, st.aliases)
      act = Types.printType(Unify.applySubst(actual, st.subst), st.aliases)
      // §9.3: fix は貼れるソース。式の位置なら期待型のプレースホルダ値で置換する（引数注釈などの位置には出さない）
      isExprPath = !path.matches(".*\\.(params|ret)(\\.[0-9]+)?$")
      fix = if isExprPath then Types.placeholder(expT, st.aliases).map(Patch.Replace(path, _)) else None
      _ <- diag(DiagKind.TypeMismatch, span, s"型が一致しません: 期待 $exp、実際 $act",
        Some(ujson.Obj("path" -> path, "expected" -> exp, "actual" -> act)),
        fix, Severity.Error)
    yield ()

  private def resolve(t: Type, span: Span, path: String): Ck[Type] =
    for
      aliases <- Ck.gets(_.aliases)
      n = Types.normalizeType(t, aliases)
      _ <- Types.findUnresolvedAlias(n) match
        case Some(u) => err(DiagKind.TypeSyntaxError, span, s"未定義の型です: '$u'", ujson.Obj("path" -> path))
        case None    => Ck.pure(())
    yield n

  private def instantiate(scheme: Scheme): Ck[Type] =
    def rename(t: Type, m: Map[Int, Type]): Type = t match
      case Type.Var(id)    => m.getOrElse(id, t)
      case Type.Arr(e)     => Type.Arr(rename(e, m))
      case Type.Union(ms)  => Type.Union(ms.map(rename(_, m)))
      case Type.Obj(fs)    => Type.Obj(fs.map { case (k, v) => (k, rename(v, m)) })
      case Type.Res(o, e)  => Type.Res(rename(o, m), rename(e, m))
      case Type.Fn(ps, r)  => Type.Fn(ps.map(rename(_, m)), rename(r, m))
      case other           => other
    Ck.traverse(scheme.vars)(id => fresh.map(f => (id, f))).map(prs => rename(scheme.body, prs.toMap))

  private def lookupValue(name: String): Ck[Option[Type]] =
    Ck.get.flatMap { st =>
      st.scope.iterator.flatMap(_.get(name)).nextOption().orElse(st.values.get(name)) match
        case Some(t) => Ck.pure(Some(t))
        case None =>
          Stdlib.schemes.get(name) match
            case Some(sc) => instantiate(sc).map(Some(_))
            case None     => Ck.pure(None)
    }

  private def litType(v: Value): Type = v match
    case Value.Nil    => Type.Nil
    case Value.Num(_) => Type.Num
    case Value.Dec(_) => Type.Dec
    case Value.Str(_) => Type.Str
    case Value.Bool(_) => Type.Bool
    case _            => Type.Nil

  // ---------- モジュール ----------

  private def dupDef(name: String, span: Span, path: String): Ck[Unit] =
    err(DiagKind.DuplicateDefinition, span, s"値名前空間の '$name' は既に定義されています", ujson.Obj("path" -> path))

  def run(defs: Vector[CoreDef]): Ck[ModuleResult] =
    for
      // 型エイリアス登録（重複は診断）
      _ <- Ck.foreach(defs) {
        case CoreDef.TypeD(name, ty, span, path) =>
          Ck.get.flatMap { st =>
            if st.aliases.contains(name) then
              err(DiagKind.DuplicateDefinition, span, s"型 '$name' は既に定義されています", ujson.Obj("path" -> path))
            else Ck.modify(s => s.copy(aliases = s.aliases.updated(name, ty)))
          }
        case _ => Ck.pure(())
      }
      // import を先にロード
      _ <- Ck.foreach(defs) {
        case CoreDef.Import(path, names, span) => loadImport(path, names, span)
        case _                                 => Ck.pure(())
      }
      // defn シグネチャを先に登録（相互再帰）
      _ <- Ck.foreach(defs) {
        case CoreDef.Defn(name, params, ret, _, pure, span, path) =>
          for
            _ <- Ck.modify(st => st.copy(defnPurity = st.defnPurity.updated(name, pure)))
            st <- Ck.get
            dup = st.values.contains(name) || st.effects.contains(name) || st.predef.contains(name)
            _ <- Ck.modify(s => s.copy(predef = s.predef + name))
            _ <-
              if dup then dupDef(name, span, path)
              else
                for
                  pts <- Ck.traverseIdx(params)((pa, i) => resolve(pa.ty, span, p(path, "params", i.toString)))
                  rt <- resolve(ret, span, p(path, "ret"))
                  _ <- Ck.modify(s => s.copy(values = s.values.updated(name, Type.Fn(pts, rt))))
                yield ()
          yield ()
        case _ => Ck.pure(())
      }
      exportsRef <- Ck.traverse(defs)(checkTop)
      // §3.8: export できるのはこのモジュールのスコープにある名前だけ
      _ <- Ck.foreach(defs.collect { case e: CoreDef.Export => e }) { e =>
        Ck.get.flatMap { s0 =>
          Ck.foreach(e.names.filterNot(n => s0.values.contains(n) || s0.aliases.contains(n) || s0.effects.contains(n))) { n =>
            err(DiagKind.UnboundSymbol, e.span, s"export された '$n' は定義されていません", ujson.Obj("path" -> "(export)", "name" -> n))
          }
        }
      }
      st <- Ck.get
      exports = exportsRef.flatten
      effDiags = Effects.checkEffects(defs, st.defnPurity)
    yield ModuleResult(st.diags ++ effDiags, st.values, st.aliases, st.effects, exports, st.defnPurity)

  private def checkTop(d: CoreDef): Ck[Vector[String]] = d match
    case _: CoreDef.Import | _: CoreDef.TypeD => Ck.pure(Vector.empty)
    case CoreDef.Export(names, _) => Ck.pure(names)
    case CoreDef.EffectD(name, ty, span, path) =>
      Ck.get.flatMap { st =>
        if st.effects.contains(name) || st.values.contains(name) then dupDef(name, span, path).as(Vector.empty[String])
        else
          resolve(ty, span, p(path, "type")).flatMap(t => Ck.modify(s => s.copy(effects = s.effects.updated(name, t)))).as(Vector.empty[String])
      }
    case defn: CoreDef.Defn => checkDefn(defn).as(Vector.empty[String])
    case CoreDef.Example(actual, expected, span, path) =>
      for
        a <- infer(actual, p(path, "args", "0"))
        e <- infer(expected, p(path, "args", "2"))
        ok <- unifyC(a, e)
        _ <- if ok then Ck.pure(()) else typeMismatch(span, path, e, a)
      yield Vector.empty[String]
    case CoreDef.Prop(_, params, body, span, path) =>
      for
        pts <- Ck.traverseIdx(params)((pa, i) => resolve(pa.ty, span, p(path, "params", i.toString)))
        aliases <- Ck.gets(_.aliases)
        _ <- Ck.foreach(params.zip(pts)) { case (pa, t) =>
          if Prop.isGeneratable(t, aliases) then Ck.pure(())
          else err(DiagKind.TypeMismatch, span,
            s"prop の forall パラメータ '${pa.name}' の型 ${Types.printType(t, aliases)} は生成できない型です（関数型・型変数は不可）",
            ujson.Obj("path" -> path))
        }
        frame = params.map(_.name).zip(pts).toMap
        _ <- withFrame(frame)(check(body, Type.Bool, p(path, "body")))
      yield Vector.empty[String]
    case CoreDef.Error(message, span, path) =>
      err(DiagKind.ParseError, span, message, ujson.Obj("path" -> path)).as(Vector.empty[String])

  private def loadImport(importPath: String, names: Vector[String], span: Span): Ck[Unit] =
    Ck.get.flatMap { st0 =>
      ModulePaths.resolveImportPath(st0.file, importPath, st0.loader.cwd) match
        case None => Ck.pure(())
        case Some(target) =>
          if !st0.loader.exists(target) then
            Ck.modify(s => s.copy(diags = s.diags :+ ModuleDiags.importNotFound(span, importPath, "(import)")))
          else if st0.cache.stack.contains(target) then
            Ck.modify(s => s.copy(diags = s.diags :+ ModuleDiags.moduleCycle(span, importPath, "(import)")))
          else
            val loaded: Ck[ModuleResult] = st0.cache.modules.get(target) match
              case Some(m) => Ck.pure(m)
              case None =>
                Ck { st =>
                  val entered = st.cache.copy(stack = target :: st.cache.stack)
                  val (r, c2) = st.loader.read(target) match
                    case Some(src) => checkSource(src, target, entered, st.loader)
                    case None =>
                      (ModuleResult.empty.copy(diagnostics = Vector(ModuleDiags.importNotFound(span, importPath, "(import)"))), entered)
                  val left = c2.copy(stack = c2.stack.drop(1), modules = c2.modules.updated(target, r))
                  (r, st.copy(cache = left))
                }
            for
              m <- loaded
              info = ModuleInfo(m.exports, m.valueTypes.keySet.toSet, m.typeAliases.keySet.toSet, m.effects.keySet.toSet)
              _ <- Ck.modify { s =>
                val withDiags = s.diags ++ m.diagnostics ++ ModuleDiags.checkImportNames(info, names, span, importPath, "(import)")
                val imported = names.foldLeft((s.values, s.aliases, s.effects)) { case ((v, a, e), n) =>
                  m.valueTypes.get(n) match
                    case Some(t) => (v.updated(n, t), a, e)
                    case None =>
                      m.typeAliases.get(n) match
                        case Some(t) => (v, a.updated(n, t), e)
                        case None    => m.effects.get(n) match
                          case Some(t) => (v, a, e.updated(n, t))
                          case None    => (v, a, e)
                }
                s.copy(diags = withDiags, values = imported._1, aliases = imported._2, effects = imported._3,
                  defnPurity = m.defnPurity.foldLeft(s.defnPurity)((acc, kv) => acc.updated(kv._1, kv._2)))
              }
            yield ()
    }

  private def checkDefn(d: CoreDef.Defn): Ck[Unit] =
    val CoreDef.Defn(name, params, ret, body, pure, span, path) = d
    Ck.get.flatMap { st =>
      if !st.predef.contains(name) && (st.values.contains(name) || st.effects.contains(name)) then dupDef(name, span, path)
      else
        val sig: Ck[(Vector[Type], Type)] = st.values.get(name) match
          case Some(Type.Fn(ps, r)) if st.predef.contains(name) => Ck.pure((ps, r))
          case _ =>
            for
              pts <- Ck.traverseIdx(params)((pa, i) => resolve(pa.ty, span, p(path, "params", i.toString)))
              rt <- resolve(ret, span, p(path, "ret"))
              _ <- Ck.modify(s => s.copy(values = s.values.updated(name, Type.Fn(pts, rt))))
            yield (pts, rt)
        for
          (pts, rt) <- sig
          frame = params.map(_.name).zip(pts).toMap
          saved <- Ck.gets(_.inImpure)
          _ <- Ck.modify(_.copy(inImpure = !pure))
          _ <- withFrame(frame)(check(body, rt, p(path, "body")))
          _ <- Ck.modify(_.copy(inImpure = saved))
          _ <- if !pure then checkHostHandlers(pts, body, path) else Ck.pure(())
        yield ()
    }

  /** §12.6: defn! の第1引数 host（obj 型）の各ハンドラが effect 宣言のシグネチャと一致するか。 */
  private def checkHostHandlers(paramTypes: Vector[Type], body: Core, path: String): Ck[Unit] =
    // §12.6: ユーザー宣言エフェクトは第1引数の host（obj）経由でのみ呼べる（グローバル注入禁止 MUST）
    def userSites: Ck[Vector[lists.effect.EffectCallSite]] =
      Ck.gets(st => Effects.findEffectCalls(body).filter(site => st.effects.contains(site.effect)))
    def noHost(why: String): Ck[Unit] =
      userSites.flatMap { sites =>
        Ck.foreach(sites) { site =>
          err(DiagKind.EffectViolation, site.span,
            s"エフェクト '${site.effect}!' の呼び出しには、defn! の第1引数に host（obj 型）が必要です（$why）",
            ujson.Obj("path" -> path, "effect" -> site.effect))
        }
      }
    paramTypes.headOption match
      case None => Ck.pure(()) // 引数なしは Effects.checkEffects が報告する
      case Some(h) =>
        prune(h).flatMap(h1 => Ck.gets(st => Types.normalizeType(h1, st.aliases))).flatMap(prune).flatMap {
          case Type.Obj(fields) =>
            Ck.foreach(Effects.findEffectCalls(body)) { site =>
              Ck.get.flatMap { st =>
                st.effects.get(site.effect) match
                  case None => Ck.pure(())
                  case Some(sig) =>
                    fields.get(site.effect) match
                      case Some(ft0) =>
                        for
                          ft <- prune(ft0)
                          ok <- unifyC(ft, sig)
                          _ <- if ok then Ck.pure(()) else typeMismatch(site.span, p(path, "body"), sig, ft)
                        yield ()
                      case None =>
                        err(DiagKind.TypeMismatch, site.span, s"host の型にエフェクト '${site.effect}!' のハンドラがありません",
                          ujson.Obj("path" -> path, "effect" -> site.effect))
              }
            }
          case _: Type.Var => Ck.pure(())
          case other => noHost(s"第1引数の型が ${Types.printTypePlain(other)} です")
        }

  // ---------- 推論 ----------

  def infer(e: Core, path: String): Ck[Type] = e match
    case Core.Lit(v, _) => Ck.pure(litType(v))
    case Core.Var(name, span) =>
      if name == "_" then
        err(DiagKind.UnboundSymbol, span, "'_' に束縛された値は参照できません", ujson.Obj("path" -> path)).flatMap(_ => fresh)
      else
        lookupValue(name).flatMap {
          case Some(t) => Ck.pure(t)
          case None =>
            err(DiagKind.UnboundSymbol, span, s"未定義のシンボルです: '$name'", ujson.Obj("path" -> path)).flatMap(_ => fresh)
        }
    case Core.Lam(params, ret, body, _, span) =>
      for
        pts <- Ck.traverseIdx(params)((pa, i) => resolve(pa.ty, span, p(path, "params", i.toString)))
        rt <- resolve(ret, span, p(path, "ret"))
        _ <- withFrame(params.map(_.name).zip(pts).toMap)(check(body, rt, p(path, "body")))
      yield Type.Fn(pts, rt)
    case app: Core.App => inferApp(app, path)
    case Core.Let(name, rhs, body, _) =>
      for
        t <- infer(rhs, p(path, "rhs"))
        r <- withFrame(Map(name -> t))(infer(body, p(path, "body")))
      yield r
    case Core.If(c, t, el, span) =>
      for
        _ <- check(c, Type.Bool, p(path, "cond"))
        t1 <- infer(t, p(path, "then"))
        t2 <- infer(el, p(path, "else"))
        ok <- unifyC(t1, t2)
        _ <- if ok then Ck.pure(()) else typeMismatch(span, path, t1, t2)
        r <- applyS(t1)
      yield r
    case Core.Field(obj, name, span) =>
      for
        ot0 <- infer(obj, p(path, "obj"))
        ot <- prune(ot0)
        r <- fieldType(ot, name, span, path)
      yield r
    case Core.Obj(fields, span) =>
      Ck.foldIdx(fields, TreeMap.empty[String, Type](using Keys.codePointOrdering)) { case (m, (name, ex), i) =>
        if m.contains(name) then
          err(DiagKind.TypeSyntaxError, span, s"obj のフィールド '$name' が重複しています",
            ujson.Obj("path" -> p(path, "fields", i.toString))).as(m)
        else infer(ex, p(path, "fields", i.toString)).map(t => m.updated(name, t))
      }.map(Type.Obj(_))
    case d: Core.Do =>
      for
        a <- fresh
        b <- fresh
        res = Type.Res(a, b)
        _ <- doCheck(d, res, path)
        r <- applyS(res)
      yield r
    case m: Core.Match =>
      for
        st <- infer(m.scrutinee, p(path, "scrutinee"))
        arms <- collectMatchArms(m, st, path)
        r <- Ck.foldIdx(arms, Option.empty[Type]) { case (result, (armPath, binds, body), _) =>
          withFrame(binds)(infer(body, armPath)).flatMap { bt =>
            result match
              case None => Ck.pure(Some(bt))
              case Some(prev) =>
                unifyC(prev, bt).flatMap(ok => (if ok then Ck.pure(()) else typeMismatch(m.span, path, prev, bt)).as(result))
          }
        }
      yield r.getOrElse(Type.Nil)
    case Core.EffectCall(_, effect, args, span) =>
      Ck.get.flatMap { st =>
        st.effects.get(effect) match
          case None =>
            err(DiagKind.UnknownEffect, span, s"未宣言のエフェクトです: '$effect!'", ujson.Obj("path" -> path)).flatMap(_ => fresh)
          case Some(sig) =>
            prune(sig).flatMap {
              case Type.Fn(fps, fr) =>
                if fps.length != args.length then
                  err(DiagKind.ArityMismatch, span, s"エフェクト '$effect!' の引数の数が一致しません: 期待 ${fps.length}、実際 ${args.length}",
                    ujson.Obj("path" -> path, "expected" -> fps.length, "actual" -> args.length)).flatMap(_ => fresh)
                else
                  Ck.foreachIdx(args)((a, i) => check(a, fps(i), p(path, "args", i.toString))).flatMap(_ => applyS(fr))
              case other =>
                for
                  ps <- Ck.traverse(args)(_ => fresh)
                  r <- fresh
                  _ <- typeMismatch(span, path, Type.Fn(ps, r), other)
                yield r
            }
      }
    case Core.Error(message, span) =>
      err(DiagKind.ParseError, span, message, ujson.Obj("path" -> path)).flatMap(_ => fresh)

  /** 引数の数が合わない呼び出しを、期待数のプレースホルダ引数を持つ呼び出しに置き換える fix（§9.3）。 */
  private def arityFix(f: Core, fps: Vector[Type], path: String): Option[Patch] = f match
    case Core.Var(name, _) =>
      val args = fps.map(t => Types.placeholder(t, Types.noAliases))
      if args.forall(_.isDefined) then Some(Patch.Replace(path, (name +: args.flatten).mkString("(", " ", ")"))) else None
    case _ => None

  private def inferApp(app: Core.App, path: String): Ck[Type] =
    val Core.App(f, args, span) = app
    def general: Ck[Type] =
      for
        ft0 <- infer(f, p(path, "fn"))
        ft <- prune(ft0)
        r <- ft match
          case Type.Fn(fps, fr) =>
            if fps.length != args.length then
              diag(DiagKind.ArityMismatch, span, s"引数の数が一致しません: 期待 ${fps.length}、実際 ${args.length}",
                Some(ujson.Obj("path" -> path, "expected" -> fps.length, "actual" -> args.length)),
                arityFix(f, fps, path), Severity.Error).flatMap(_ => fresh)
            else
              Ck.foreachIdx(args)((a, i) => check(a, fps(i), p(path, "args", i.toString))).flatMap(_ => applyS(fr))
          case v: Type.Var =>
            for
              ps <- Ck.traverse(args)(_ => fresh)
              r <- fresh
              _ <- unifyC(v, Type.Fn(ps, r))
              _ <- Ck.foreachIdx(args)((a, i) => check(a, ps(i), p(path, "args", i.toString)))
              rr <- applyS(r)
            yield rr
          case other =>
            for
              ps <- Ck.traverse(args)(_ => fresh)
              r <- fresh
              _ <- typeMismatch(span, path, Type.Fn(ps, r), other)
            yield r
      yield r
    f match
      case Core.Var(name, _) =>
        val arith = Set("+", "-", "*", "/", "<", "<=", ">", ">=")
        val arithStep: Ck[Option[Type]] =
          if arith.contains(name) && args.length == 2 then
            for
              a0 <- infer(args(0), p(path, "args", "0"))
              t1 <- prune(a0)
              b0 <- infer(args(1), p(path, "args", "1"))
              t2 <- prune(b0)
              r <- (t1, t2) match
                case (Type.Dec, Type.Dec) =>
                  Ck.pure(Some(if Set("<", "<=", ">", ">=").contains(name) then Type.Bool else Type.Dec))
                case (Type.Num, Type.Num) => Ck.pure(None)
                case _ => typeMismatch(span, path, t1, t2).flatMap(_ => fresh.map(Some(_)))
            yield r
          else Ck.pure(None)
        arithStep.flatMap {
          case Some(t) => Ck.pure(t)
          case None =>
            variadic.get(name) match
              case Some(kind) =>
                for
                  param <- if kind == "string" then Ck.pure(Type.Str: Type) else fresh
                  _ <- Ck.foreachIdx(args)((a, i) => check(a, param, p(path, "args", i.toString)))
                  r <- if name == "array" then applyS(param).map(Type.Arr(_)) else Ck.pure(Type.Str: Type)
                yield r
              case None => general
        }
      case _ => general

  // ---------- 検査 ----------

  def check(e: Core, expected: Type, path: String): Ck[Unit] =
    prune(expected).flatMap { exp =>
      e match
        case Core.Lam(params, _, body, _, span) =>
          for
            pts <- Ck.traverseIdx(params)((pa, i) => resolve(pa.ty, span, p(path, "params", i.toString)))
            handled <- exp match
              case Type.Fn(eps, er) if eps.length == params.length =>
                for
                  _ <- Ck.foreachIdx(pts) { (pt, i) =>
                    unifyC(pt, eps(i)).flatMap(ok => if ok then Ck.pure(()) else typeMismatch(span, p(path, "params", i.toString), eps(i), pt))
                  }
                  _ <- withFrame(params.map(_.name).zip(eps).toMap)(check(body, er, p(path, "body")))
                yield true
              case _ => Ck.pure(false)
            _ <-
              if handled then Ck.pure(())
              else
                for
                  t <- infer(e, path)
                  ok <- unifyC(t, expected)
                  _ <- if ok then Ck.pure(()) else typeMismatch(span, path, expected, t)
                yield ()
          yield ()
        case Core.If(c, t, el, _) =>
          check(c, Type.Bool, p(path, "cond")).flatMap(_ => check(t, expected, p(path, "then"))).flatMap(_ => check(el, expected, p(path, "else")))
        case Core.Let(name, rhs, body, _) =>
          infer(rhs, p(path, "rhs")).flatMap(t => withFrame(Map(name -> t))(check(body, expected, p(path, "body"))))
        case d: Core.Do => doCheck(d, expected, path)
        case Core.App(Core.Var("array", _), args, _) if variadic.contains("array") =>
          // §5 双方向: 期待型が (Array T) なら各要素を T で検査する（要素側に期待型を伝播）
          Ck.gets(st => Types.normalizeType(exp, st.aliases)).flatMap(prune).flatMap {
            case Type.Arr(el) => Ck.foreachIdx(args)((a, i) => check(a, el, p(path, "args", i.toString)))
            case _ =>
              for
                t <- infer(e, path)
                ok <- unifyC(t, expected)
                _ <- if ok then Ck.pure(()) else typeMismatch(e.span, path, expected, t)
              yield ()
          }
        case m: Core.Match =>
          for
            st <- infer(m.scrutinee, p(path, "scrutinee"))
            arms <- collectMatchArms(m, st, path)
            _ <- Ck.foreach(arms) { case (armPath, binds, body) => withFrame(binds)(check(body, expected, armPath)) }
          yield ()
        case _ =>
          for
            t <- infer(e, path)
            ok <- unifyC(t, expected)
            _ <- if ok then Ck.pure(()) else typeMismatch(e.span, path, expected, t)
          yield ()
    }

  private def doCheck(d: Core.Do, expected: Type, path: String): Ck[Unit] =
    val Core.Do(binds, body, span) = d
    for
      exp0 <- prune(expected)
      aliases <- Ck.gets(_.aliases)
      exp1 <- exp0 match
        case _: Type.Alias => prune(Types.normalizeType(exp0, aliases))
        case _             => Ck.pure(exp0)
      exp <- exp1 match
        case Type.Var(id) =>
          for
            a <- fresh
            b <- fresh
            _ <- Ck.modify { st =>
              val grown = if st.subst.length <= id then st.subst ++ Vector.fill(id + 1 - st.subst.length)(Option.empty[Type]) else st.subst
              st.copy(subst = grown.updated(id, Some(Type.Res(a, b))))
            }
            r <- prune(expected)
          yield r
        case other => Ck.pure(other)
      _ <- exp match
        case Type.Res(_, errT) => doBinds(binds, body, exp, errT, span, path)
        case _ =>
          for
            a <- fresh
            b <- fresh
            _ <- typeMismatch(span, path, Type.Res(a, b), expected)
          yield ()
    yield ()

  private def doBinds(binds: Vector[CDoBind], body: Core, exp: Type, errT: Type, span: Span, path: String): Ck[Unit] =
    def loop(i: Int, pushed: Int): Ck[Int] =
      if i >= binds.length then Ck.pure(pushed)
      else
        val b = binds(i)
        val bindPath = p(path, "binds", i.toString)
        def push(name: String, t: Type): Ck[Int] =
          Ck.modify(st => st.copy(scope = Map(name -> t) :: st.scope)).as(pushed + 1)
        for
          ti0 <- infer(b.expr, bindPath)
          ti <- prune(ti0)
          inImpure <- Ck.gets(_.inImpure)
          next <- b.expr match
            case _: Core.EffectCall if inImpure =>
              if b.name != "_" then
                (ti match
                  case Type.Res(ok, _) => applyS(ok)
                  case _               => applyS(ti)).flatMap(bound => push(b.name, bound))
              else Ck.pure(pushed)
            case _ =>
              ti match
                case Type.Res(okT, _) =>
                  val want = Type.Res(okT, errT)
                  for
                    ok <- unifyC(ti, want)
                    _ <- if ok then Ck.pure(()) else typeMismatch(span, bindPath, want, ti)
                    n <- if b.name != "_" then applyS(okT).flatMap(bound => push(b.name, bound)) else Ck.pure(pushed)
                  yield n
                case _ =>
                  for
                    okT <- fresh
                    _ <- typeMismatch(span, bindPath, Type.Res(okT, errT), ti)
                    n <- if b.name != "_" then push(b.name, okT) else Ck.pure(pushed)
                  yield n
          r <- loop(i + 1, next)
        yield r
    for
      n <- loop(0, 0)
      _ <- check(body, exp, p(path, "body"))
      _ <- Ck.modify(st => st.copy(scope = st.scope.drop(n)))
    yield ()

  private def collectMatchArms(m: Core.Match, st: Type, path: String): Ck[Vector[(String, Map[String, Type], Core)]] =
    val arms = m.arms
    val span = m.span
    for
      s <- prune(st)
      stNow <- Ck.get
      ex = Exhaustive.checkExhaustive(s, arms.map(_.pattern), stNow.subst, stNow.aliases)
      _ <-
        if ex.missing.isEmpty then Ck.pure(())
        else
          val missingStr = ex.missing.map(Exhaustive.printPattern)
          diag(DiagKind.NonExhaustive, span, s"match が網羅的ではありません。不足パターン: ${missingStr.mkString(", ")}",
            Some(ujson.Obj("path" -> path, "missing" -> ujson.Arr.from(missingStr.map(ujson.Str(_))))),
            Some(Patch.Insert(p(path, "arms"), ex.missing.map(mp => s"[${Exhaustive.printPattern(mp)} \"...\"]").mkString(" "))),
            Severity.Error)
      _ <- Ck.foreach(ex.redundant) { i =>
        diag(DiagKind.RedundantArm, arms(i).body.span, s"アーム $i は到達不能です（冗長アーム）",
          Some(ujson.Obj("path" -> p(path, "arms", i.toString), "arm" -> i)),
          Some(Patch.Delete(p(path, "arms", i.toString))), Severity.Warning)
      }
      remaining0: Option[Vector[Type]] = s match
        case Type.Union(ms) => Some(ms)
        case _              => None
      res <- Ck.foldIdx(arms, (remaining0, Vector.empty[(String, Map[String, Type], Core)])) { case ((remaining, out), arm, i) =>
        val armPath = p(path, "arms", i.toString)
        val targetAndRem: Ck[(Type, Option[Vector[Type]])] = remaining match
          case None => Ck.pure((s, None))
          case Some(rem) =>
            arm.pattern match
              case _: CPat.Var | _: CPat.Wildcard =>
                Ck.gets(_.aliases).map(al => (Type.Union(Types.normalizeUnion(rem, al)), Some(Vector.empty[Type])))
              case _ =>
                Ck.findFirst(rem)(mt => matchPattern(arm.pattern, mt, true, span, armPath).map(_.isDefined)).map {
                  case Some(h) => (rem(h), Some(rem.patch(h, Nil, 1)))
                  case None    => (s, Some(Vector.empty[Type]))
                }
        for
          tr <- targetAndRem
          binds <- matchPattern(arm.pattern, tr._1, false, span, armPath)
        yield (tr._2, out :+ ((armPath, binds.getOrElse(Map.empty[String, Type]), arm.body)))
      }
    yield res._2

  private def matchPattern(pt: CPat, scrut: Type, quiet: Boolean, span: Span, path: String): Ck[Option[Map[String, Type]]] =
    prune(scrut).flatMap { s =>
      def mismatchQ(want: Type): Ck[Unit] = if quiet then Ck.pure(()) else typeMismatch(span, path, want, s)
      pt match
        case _: CPat.Wildcard => Ck.pure(Some(Map.empty))
        case CPat.Var(name, _) => Ck.pure(Some(Map(name -> s)))
        case CPat.Lit(value, _) =>
          val ptT: Type = value match
            case Value.Nil    => Type.Nil
            case Value.Str(sv) => Type.Lit(sv)
            case Value.Num(_) => Type.Num
            case Value.Dec(_) => Type.Dec
            case Value.Bool(_) => Type.Bool
            case _            => Type.Nil
          unifyC(ptT, s).flatMap { ok =>
            if ok then Ck.pure(Some(Map.empty[String, Type])) else mismatchQ(ptT).as(None)
          }
        case CPat.Obj(fields, _) =>
          s match
            case Type.Obj(sf) =>
              def go(i: Int, acc: Map[String, Type]): Ck[Option[Map[String, Type]]] =
                if i >= fields.length then Ck.pure(Some(acc))
                else
                  val (name, sub) = fields(i)
                  sf.get(name) match
                    case None =>
                      fresh.flatMap(fv => mismatchQ(Type.Obj(TreeMap(name -> fv)(using Keys.codePointOrdering)))).as(None)
                    case Some(ft) =>
                      matchPattern(sub, ft, quiet, span, p(path, name)).flatMap {
                        case None     => Ck.pure(None)
                        case Some(bs) => go(i + 1, acc ++ bs)
                      }
              go(0, Map.empty)
            case _ =>
              Ck.traverse(fields)(f => fresh.map(v => (f._1, v))).flatMap(fs => mismatchQ(Type.Obj(Keys.mapOf(fs)))).as(None)
        case CPat.Arr(elements, _) =>
          s match
            case Type.Arr(el) =>
              def go(i: Int, acc: Map[String, Type]): Ck[Option[Map[String, Type]]] =
                if i >= elements.length then Ck.pure(Some(acc))
                else
                  matchPattern(elements(i), el, quiet, span, path).flatMap {
                    case None     => Ck.pure(None)
                    case Some(bs) => go(i + 1, acc ++ bs)
                  }
              go(0, Map.empty)
            case _ => fresh.flatMap(v => mismatchQ(Type.Arr(v))).as(None)
        case CPat.Or(patterns, _) =>
          def go(i: Int): Ck[Option[Map[String, Type]]] =
            if i >= patterns.length then mismatchQ(s).as(None)
            else
              matchPattern(patterns(i), s, true, span, path).flatMap {
                case Some(b) => Ck.pure(Some(b))
                case None    => go(i + 1)
              }
          go(0)
    }

  private def fieldType(ot: Type, name: String, span: Span, path: String): Ck[Type] = ot match
    case Type.Union(members) =>
      for
        aliases <- Ck.gets(_.aliases)
        types <- Ck.traverse(members) {
          case Type.Obj(fs) if fs.contains(name) => Ck.pure(fs.get(name))
          case m =>
            err(DiagKind.TypeMismatch, span, s"フィールド '$name' が ${Types.printType(m, aliases)} にはありません", ujson.Obj("path" -> path)).as(None)
        }
        ts = types.flatten
      yield
        if ts.isEmpty then Type.Nil
        else if ts.length == 1 then ts.headOption.getOrElse(Type.Nil)
        else Type.Union(Types.normalizeUnion(ts, aliases))
    case Type.Obj(fs) if fs.contains(name) => Ck.pure(fs.get(name).getOrElse(Type.Nil))
    case _ =>
      fresh.flatMap(v => typeMismatch(span, path, Type.Obj(TreeMap(name -> v)(using Keys.codePointOrdering)), ot)).flatMap(_ => fresh)

  /** 式の型だけを推論する（REPL の type-of 用）。 */
  def inferExpr(e: Core, st: CkSt): (Type, CkSt) =
    infer(e, "(expr)").flatMap(t => applyS(t)).run(st)
