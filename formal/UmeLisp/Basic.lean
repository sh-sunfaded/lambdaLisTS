/-!
# UmeLisp 形式検証: 共通の前提

- 対象: sh-sunfaded/ume-lisp main f417b7a、docs/spec-v0.3.md（v0.3.1 changelog を含む）
- 証明支援系: Lean 4.37.0（core のみ。Mathlib は使わない）
- 監査: 各ステージの主定理に `#print axioms` を付け、
  propext / Classical.choice / Quot.sound 以外の公理と sorryAx が無いことを確認する。
-/
namespace UmeLisp

/-- ステージ0の目印。ステージ1以降で置き換える。 -/
def stage : Nat := 0

end UmeLisp
