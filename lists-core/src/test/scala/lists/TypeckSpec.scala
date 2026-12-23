package lists

import lists.ast.*
import lists.diag.*
import lists.typeck.{Checker, ModuleCache, ModuleResult}
import org.scalatest.funsuite.AnyFunSuite

/** §6-7, §9: 型検査・網羅性・エフェクト・名前規約・モジュール。 */
class TypeckSpec extends AnyFunSuite:

  private def checkFixture(name: String): ModuleResult =
    Checker.checkFile(TS.fixturePath(name), ModuleCache.empty, TS.Disk)._1

  private def checkSrc(src: String): ModuleResult = checkSrcAs(src, "test.ume")

  private def checkSrcAs(src: String, file: String): ModuleResult =
    Checker.checkSource(src, file, ModuleCache.empty, lists.module.ModuleLoader.none)._1

  private def kinds(r: ModuleResult): Vector[DiagKind] = r.diagnostics.map(_.kind)

  /** span.file を basename に正規化した診断 JSON。 */
  private def normalized(ds: Vector[Diagnostic]): ujson.Value =
    def go(v: ujson.Value): ujson.Value = v match
      case o: ujson.Obj =>
        ujson.Obj.from(o.obj.toVector.map {
          case ("span", s: ujson.Obj) =>
            val file = s.obj.get("file").flatMap(_.strOpt).map(f => f.substring(f.lastIndexOf('/') + 1)).getOrElse("")
            "span" -> ujson.Obj.from(s.obj.toVector.map { case ("file", _) => "file" -> ujson.Str(file); case kv => kv })
          case (k, x) => k -> go(x)
        })
      case a: ujson.Arr => ujson.Arr.from(a.arr.toVector.map(go))
      case other        => other
    go(TS.diagJson(ds))

  private def sortedKeys(v: ujson.Value): ujson.Value = v // ujson.Obj の等価性はキー順に依存しない

  test("money / cart: 型は golden と一致し、診断はゼロ") {
    List("money.ume", "cart.ume").foreach { f =>
      val r = checkFixture(f)
      assert(r.diagnostics.isEmpty, s"$f: ${r.diagnostics}")
      val types = ujson.Obj.from(Checker.typeOfAll(r).toVector.map { case (k, v) => k -> ujson.Str(v) })
      assert(types == TS.golden(s"$f.types.json"), f)
    }
  }

  test("name-convention golden") {
    val r = checkSrcAs("(export badName)\n(defn badName (x : number) : number x)\n", "bad-name.ume")
    val nc = r.diagnostics.filter(_.kind == DiagKind.NameConvention)
    assert(nc.length == 2)
    assert(nc.forall(d => d.fix.exists { case Patch.Replace(_, t) => t == "bad-name"; case _ => false }))
    assert(TS.diagJson(r.diagnostics) == TS.golden("name-convention.diagnostics.json"))
  }

  test("type-mismatch golden: (defn f () : number (ok \"a\"))") {
    val r = checkSrc("(defn f () : number (ok \"a\"))")
    assert(r.diagnostics.length == 1)
    val d = r.diagnostics.headOption.getOrElse(fail("no diag"))
    assert(d.kind == DiagKind.TypeMismatch)
    assert(d.data.exists(_("expected").str == "number"))
    assert(d.data.exists(_("actual").str.contains("(Result string")))
    assert(d.fix.contains(Patch.Replace("(defn f).body", "0")))
    assert(TS.diagJson(r.diagnostics) == TS.golden("failure.type-mismatch.json"))
  }

  test("T2: stock.ume の網羅性エラー（不足パターンと fix テンプレート）") {
    val r = checkFixture("stock.ume")
    val d = r.diagnostics.find(_.kind == DiagKind.NonExhaustive).getOrElse(fail("none"))
    assert(d.severity == Severity.Error)
    assert(d.data.exists(_("missing").arr.map(_.str).toVector == Vector("(obj (tag \"OutOfStock\"))")))
    assert(d.fix.exists { case Patch.Insert(p, t) => p == "(defn show-error).body.arms" && t.contains("[(obj (tag \"OutOfStock\")) \"...\"]"); case _ => false })
    assert(normalized(r.diagnostics) == TS.golden("t2.stock.diagnostics.json"))
  }

  test("T6: effects.ume のエフェクト違反（defn! への置換 fix）。メッセージ文言は比較しない") {
    val r = checkFixture("effects.ume")
    val d = r.diagnostics.find(_.kind == DiagKind.EffectViolation).getOrElse(fail("none"))
    assert(d.message.contains("log!"))
    // §9.3: fix は貼れるソース（defn! への変更と host 引数の追加を含むフォーム全体）
    assert(d.fix.exists {
      case Patch.Replace("(defn pure-run)", t) =>
        t.startsWith("(defn! pure-run (host : (obj (log : (fn (a0 : string) : nil)))) (x : number)")
      case _ => false
    })
    val fixed = d.fix match
      case Some(Patch.Replace(_, t)) => checkSrc("(effect log : (fn (s : string) : nil))\n" + t)
      case _                         => fail("no fix")
    assert(fixed.diagnostics.isEmpty, fixed.diagnostics.toString)
    def drop(v: ujson.Value): ujson.Value = v match
      case a: ujson.Arr => ujson.Arr.from(a.arr.toVector.map(x => ujson.Obj.from(x.obj.toVector.filter(_._1 != "message"))))
      case o            => o
    assert(drop(normalized(r.diagnostics)) == drop(TS.golden("t6.effects.diagnostics.json")))
  }

  test("T4: モジュール import / 循環検出 / not-exported / import-not-found") {
    assert(checkFixture("money.ume").diagnostics.isEmpty)
    assert(checkFixture("cart.ume").diagnostics.isEmpty)
    List("cycle-a.ume", "cycle-b.ume").foreach { n =>
      assert(kinds(checkFixture(n)).contains(DiagKind.ModuleCycle), n)
    }
    assert(kinds(checkFixture("mod-missing.ume")).contains(DiagKind.ImportNotFound))
    assert(kinds(checkFixture("mod-use-bad.ume")).contains(DiagKind.NotExported))
    assert(checkFixture("mod-use-ok.ume").diagnostics.isEmpty)
    assert(checkFixture("mod-use-type.ume").diagnostics.isEmpty)
  }

  test("T3: do の早期 return — cart-spy は診断ゼロ") {
    assert(checkFixture("cart-spy.ume").diagnostics.isEmpty)
  }

  test("双方向型検査: 算術・比較・if・match・Result 伝播") {
    assert(checkSrc("(defn f (a : number) (b : number) : number (+ a b))").diagnostics.isEmpty)
    assert(checkSrc("(defn f (a : number) : bool (< a 1))").diagnostics.isEmpty)
    assert(kinds(checkSrc("(defn f (a : number) : string (+ a 1))")).contains(DiagKind.TypeMismatch))
    assert(kinds(checkSrc("(defn f () : number (undefined-fn 1))")).contains(DiagKind.UnboundSymbol))
    assert(kinds(checkSrc("(defn f (a : number) : number (+ a))")).nonEmpty)
    val arity = checkSrc("(defn g (a : number) : number a)\n(defn f () : number (g 1 2))")
    assert(kinds(arity).contains(DiagKind.ArityMismatch))
  }

  test("単相化: map / fold-left / find は多相に推論される") {
    val r = checkSrc("(defn f (xs : (Array number)) : (Array string) (map xs (fn (x : number) : string (str x))))\n(defn g (xs : (Array number)) : number (fold-left xs 0 (fn (a : number) (x : number) : number (+ a x))))")
    assert(r.diagnostics.isEmpty, r.diagnostics.toString)
  }

  test("Maranget 網羅性: union 残り・リテラル・配列・or パターン") {
    val ok = checkSrc("(type T (union (obj (tag \"A\")) (obj (tag \"B\"))))\n(defn f (t : T) : number (match t [(obj (tag \"A\")) 1] [(obj (tag \"B\")) 2]))")
    assert(ok.diagnostics.isEmpty, ok.diagnostics.toString)
    val bad = checkSrc("(type T (union (obj (tag \"A\")) (obj (tag \"B\"))))\n(defn f (t : T) : number (match t [(obj (tag \"A\")) 1]))")
    assert(kinds(bad).contains(DiagKind.NonExhaustive))
    val redundant = checkSrc("(defn f (x : number) : number (match x [_ 1] [0 2]))")
    assert(kinds(redundant).contains(DiagKind.RedundantArm))
    val lit = checkSrc("(defn f (x : number) : number (match x [0 1] [1 2]))")
    assert(kinds(lit).contains(DiagKind.NonExhaustive))
    val arr = checkSrc("(defn f (xs : (Array number)) : number (match xs [(Array) 0] [_ 9]))")
    assert(arr.diagnostics.isEmpty, arr.diagnostics.toString)
    val orp = checkSrc("(defn f (x : number) : number (match x [(or 0 1) 1] [_ 2]))")
    assert(orp.diagnostics.isEmpty, orp.diagnostics.toString)
  }

  test("§7 エフェクト: 純粋関数内の ! 呼び出しは effect-violation、defn! なら OK、未宣言は unknown-effect") {
    val bad = checkSrc("(effect log : (fn (s : string) : nil))\n(defn f (h : (obj (log : (fn (s : string) : nil)))) : nil (log! \"x\"))")
    assert(kinds(bad).contains(DiagKind.EffectViolation))
    val ok = checkSrc("(effect log : (fn (s : string) : nil))\n(defn! f (host : (obj (log : (fn (s : string) : nil)))) : nil (log! \"x\"))")
    assert(ok.diagnostics.isEmpty, ok.diagnostics.toString)
    val unknown = checkSrc("(defn! f (host : (obj)) : nil (nope! \"x\"))")
    assert(kinds(unknown).contains(DiagKind.UnknownEffect))
  }

  test("§7.2 推移: defn! を呼ぶ純粋関数は effect-violation") {
    val r = checkSrc("(effect log : (fn (s : string) : nil))\n(defn! a (host : (obj (log : (fn (s : string) : nil)))) : nil (log! \"x\"))\n(defn b (host : (obj (log : (fn (s : string) : nil)))) : nil (a host))")
    assert(kinds(r).contains(DiagKind.EffectViolation), r.diagnostics.toString)
  }

  test("§9: 重複定義・型構文エラー・prop/example の型検査") {
    assert(kinds(checkSrc("(defn f () : number 1)\n(defn f () : number 2)")).contains(DiagKind.DuplicateDefinition))
    assert(checkSrc("(example (+ 1 2) => 3)").diagnostics.isEmpty)
    assert(kinds(checkSrc("(example (+ 1 2) => \"x\")")).contains(DiagKind.TypeMismatch))
    assert(kinds(checkSrc("(prop \"p\" (forall [(x : number)] (+ x 1)))")).contains(DiagKind.TypeMismatch))
  }

  test("decimal: 型検査（dec 同士の算術・to-dec/to-num）") {
    val r = checkSrc("(defn f (a : decimal) (b : decimal) : decimal (+ a b))\n(defn g (n : number) : decimal (to-dec n))")
    assert(r.diagnostics.isEmpty, r.diagnostics.toString)
    assert(kinds(checkSrc("(defn f (a : decimal) (b : number) : decimal (+ a b))")).contains(DiagKind.TypeMismatch))
  }

  test("診断 JSON の形: kind/severity/span/message、span は UTF-8 バイトオフセット") {
    val r = checkSrc("(defn f () : number \"あ\")")
    val j = TS.diagJson(r.diagnostics)
    assert(j(0)("span")("start").num.toInt == 20)
    assert(j(0)("severity").str == "error")
  }
