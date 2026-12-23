import UmeLisp.Semantics.Prim
/-!
# 部分型（仕様 §6.2、§6.4。ステージ0の Q1 で決めた「向きのある部分型」）

`Sub S T` は「S 型の値を T 型が期待される所に渡してよい」。Scala 実装 `Unify.unify` の向きを決めて
健全な形に直したもので、実装とは次の点が違う（ステージ0の反例 P1〜P3 に対応）。

- union が右にあるときは「どれかのメンバー」、左にあるときは「全メンバー」（実装は左でも「どれか」= P1）
- 関数の引数は反変、戻り値は共変（実装と仕様 §6.4 は引数も同じ向き = P2）
- 文字列リテラル型は `lit s <: str` だけで、逆は不可（実装は両向き = P3）
- obj は幅と深さ（`gs` の各フィールドが `fs` にあり、その型が部分型）。仕様 §6.2 の幅部分型。
  フィールドは連想リストの先頭の出現で引く（重複があっても値の側と同じ引き方になる）
- Array と Result は共変（値が不変なので健全）

推移律は規則に入れない。ステージ2で補題として示す。
-/
namespace UmeLisp

inductive Sub : Ty → Ty → Prop where
  | refl (t : Ty) : Sub t t
  | litStr (s : String) : Sub (.lit s) .str
  | arr {a b : Ty} : Sub a b → Sub (.arr a) (.arr b)
  | res {o₁ e₁ o₂ e₂ : Ty} : Sub o₁ o₂ → Sub e₁ e₂ → Sub (.res o₁ e₁) (.res o₂ e₂)
  | fn {ps qs : List Ty} {r₁ r₂ : Ty} :
      ps.length = qs.length →
      (∀ i (h₁ : i < ps.length) (h₂ : i < qs.length), Sub qs[i] ps[i]) → Sub r₁ r₂ →
      Sub (.fn ps r₁) (.fn qs r₂)
  | obj {fs gs : List (String × Ty)} :
      (∀ k t, assocGet gs k = some t → (assocGet fs k).isSome) →
      (∀ k s t, assocGet gs k = some t → assocGet fs k = some s → Sub s t) → Sub (.obj fs) (.obj gs)
  | unionR {s t : Ty} {ms : List Ty} : t ∈ ms → Sub s t → Sub s (.union ms)
  | unionL {t : Ty} {ms : List Ty} : (∀ m ∈ ms, Sub m t) → Sub (.union ms) t

end UmeLisp
