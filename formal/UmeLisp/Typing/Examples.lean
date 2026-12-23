import UmeLisp.Typing.Typing
/-!
# ステージ1の基本補題: 規則がステージ0の反例 P1〜P3 を退け、ふつうのプログラムには型を付けること

型安全性そのもの（進行と保存）はステージ2で扱う。
-/
namespace UmeLisp

theorem not_sub_nil_num : ¬ Sub .nil .num := by
  intro h; cases h

/-- P1: `(Option number)` は `number` の部分型ではない。 -/
theorem not_sub_option_num_num : ¬ Sub (Ty.option .num) .num := by
  intro h
  cases h with
  | unionL hall => exact not_sub_nil_num (hall .nil (by simp))

/-- P3: `string` はリテラル型 `"A"` の部分型ではない（逆向きは `Sub.litStr`）。 -/
theorem not_sub_str_lit (s : String) : ¬ Sub .str (.lit s) := by
  intro h; cases h

/-- P2: 関数の引数は反変。`number → number` は `(Option number) → number` の部分型ではない。 -/
theorem not_sub_fn_num_option :
    ¬ Sub (.fn [.num] .num) (.fn [Ty.option .num] .num) := by
  intro h
  cases h with
  | fn _ hps _ => exact not_sub_option_num_num (hps .num (Ty.option .num) (by simp))

/-- 逆向き（`(Option number) → number` を `number → number` として使う）は許される。 -/
theorem sub_fn_option_num :
    Sub (.fn [Ty.option .num] .num) (.fn [.num] .num) :=
  .fn rfl (fun p q h => by
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact .unionR (t := .num) (by simp) (.refl _)) (.refl _)

theorem sub_lit_str (s : String) : Sub (.lit s) .str := .litStr s

theorem sub_num_option : Sub .num (Ty.option .num) := .unionR (by simp) (.refl _)

/-- `(+ x 1)` は `x : number` のもとで number。 -/
example : HasType [] [("x", .num)] (.app (.prim .add) [.var "x", .lit (.num 1)]) .num :=
  .app (.prim (.arithNum (by simp))) (.cons (.var rfl) (.cons .lit .nil))

/-- P4 の式 `(if c 1 (nth (array 1) 9))` の型は `(Option number)`（then 側の number ではない）。 -/
example : HasType [] [("c", .bool)]
    (.ite (.var "c") (.lit (.num 1))
      (.app (.prim .nth) [.app (.prim .array) [.lit (.num 1)], .lit (.num 9)]))
    (Ty.option .num) :=
  .ite (.var rfl) (.sub .lit sub_num_option)
    (.app (.prim (.nth .num))
      (.cons (.app (.prim (.array 1 .num)) (.cons .lit .nil)) (.cons .lit .nil)))

/-- `(defn fact (n : number) : number (if (<= n 1) 1 (* n (fact (- n 1)))))` -/
def factDefn : Defn :=
  { name := "fact", params := [("n", .num)], ret := .num, pure := true,
    body := .ite (.app (.prim .le) [.var "n", .lit (.num 1)]) (.lit (.num 1))
      (.app (.prim .mul) [.var "n",
        .app (.var "fact") [.app (.prim .sub) [.var "n", .lit (.num 1)]]]) }

theorem fact_typed : ProgTy [factDefn] where
  nodup := by simp [factDefn]
  pure := by simp [factDefn]
  body := by
    intro d hd
    simp at hd
    subst hd
    exact .ite
      (.app (.prim (.cmpNum (by simp))) (.cons (.var rfl) (.cons .lit .nil)))
      .lit
      (.app (.prim (.arithNum (by simp)))
        (.cons (.var rfl)
          (.cons (.app (.global rfl rfl)
            (.cons (.app (.prim (.arithNum (by simp))) (.cons (.var rfl) (.cons .lit .nil))) .nil)) .nil)))

/-! ## P5: 幅部分型と obj パターン

`(type A (obj (tag "A") (x : number)))`、`(type B (obj (tag "B")))` のとき、
`(match u [(obj (x n)) (+ n 1)] [_ 0])`（`u : (union A B)`）を実装は受け入れるが、
幅部分型で B の値が x を持ちうる（`(obj (tag "B") (x "s"))`）ので、実行時に n が string になる。
モデルの規則は、B が x を持たず、かつ B を除外できない（`Refutes` が示せない）ので、このアームを退ける。
-/

def tyA : Ty := .obj [("tag", .lit "A"), ("x", .num)]
def tyB : Ty := .obj [("tag", .lit "B")]
def patX : Pat := .obj [("x", .var "n")]

theorem not_refutes_patX_B : ¬ Refutes patX tyB := by
  intro h
  cases h with
  | objKind hk => simp [Ty.notObjUnion, tyB] at hk
  | objField hmem hget _ =>
    simp at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    simp [assocGet] at hget

theorem not_patTy_patX_B (Δ Δ' : TyEnv) : ¬ PatTy patX tyB Δ Δ' := by
  intro h
  cases h with
  | obj hobj =>
    cases hobj with
    | cons hget _ _ => simp [assocGet] at hget

theorem p5_arm_rejected (Δ' : TyEnv) : ¬ PatTy patX (.union [tyA, tyB]) [] Δ' := by
  intro h
  cases h with
  | union hall => exact not_patTy_patX_B _ _ (hall tyB (by simp) not_refutes_patX_B)

end UmeLisp
