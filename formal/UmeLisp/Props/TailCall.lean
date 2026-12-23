import UmeLisp.Semantics.BigStep
/-!
# 末尾呼び出しと呼び出し深さ（ステージ6、仕様 §8.5）

評価器の「スタック」は `St.depth`（非末尾位置で活性中の名前つき関数の数）。
連結リスト状の値 `chain k` をたどる 2 つの関数で、任意の長さについて次を示す。

- `loop`（再帰呼び出しが末尾位置）: 深さは呼び出し時の +1 のまま変わらない。k がいくら大きくても
  MAX_CALL_DEPTH を超えない（定数スタック）
- `deep`（再帰呼び出しが let の右辺 = 非末尾位置）: 深さは 1 段ごとに 1 増え、
  開始時の深さ + k が MAX_CALL_DEPTH を超えるときに限って depth-exceeded になる
-/
namespace UmeLisp.TailCall

set_option linter.unusedSimpArgs false

/-- 長さ k の連結リスト（`(obj (next …))` を k 回、最後は nil）。 -/
def chain : Nat → Val
  | 0 => .nil
  | k + 1 => .obj [("next", chain k)]

def arms (tailExpr : Expr) : List (Pat × Expr) :=
  [(.lit .nil, .lit .nil), (.obj [("next", .var "n")], tailExpr)]

/-- `(defn loop (x : T) : nil (match x [nil nil] [(obj (next n)) (loop n)]))` -/
def loopBody : Expr := .match_ (.var "x") (arms (.app (.var "loop") [.var "n"]))
/-- `(defn deep (x : T) : nil (match x [nil nil] [(obj (next n)) (let [r (deep n)] r)]))` -/
def deepBody : Expr := .match_ (.var "x") (arms (.let_ "r" (.app (.var "deep") [.var "n"]) (.var "r")))

def prog : Prog :=
  [{ name := "loop", params := [("x", .nil)], ret := .nil, body := loopBody, pure := true },
   { name := "deep", params := [("x", .nil)], ret := .nil, body := deepBody, pure := true }]

variable {M : Model}

theorem st_eta (st : St) : ({ st with depth := st.depth } : St) = st := by cases st; rfl

/-- 末尾再帰の 1 段: 燃料が 2 減るだけで、深さも記録もそのまま次の段に進む。 -/
theorem loop_step (n k : Nat) (st : St) :
    eval M prog (n + 4) [("x", chain (k + 1))] st true loopBody =
    eval M prog (n + 2) [("x", chain k)] st true loopBody := by
  simp [eval, evalList, loopBody, arms, findArm, matchPat, matchObj, chain, lookupVar, assocGet, globalVal,
    prog, restoreDepth, valEq, Lit.toVal, bindParams]

theorem loop_base (n : Nat) (st : St) :
    eval M prog (n + 2) [("x", chain 0)] st true loopBody = (.ok .nil, st) := by
  simp [eval, loopBody, arms, findArm, matchPat, chain, lookupVar, assocGet, restoreDepth, valEq, Lit.toVal]

theorem loop_body (k n : Nat) (st : St) :
    eval M prog (n + 2 * k + 2) [("x", chain k)] st true loopBody = (.ok .nil, st) := by
  induction k generalizing n with
  | zero => exact loop_base n st
  | succ k ih =>
    rw [show n + 2 * (k + 1) + 2 = (n + 2 * k) + 4 by omega, loop_step]
    exact ih n

/-- 定数スタック: 長さ k によらず、末尾再帰の `loop` は深さを呼び出し時の +1 より増やさず、
    MAX_CALL_DEPTH に達しない（呼び出し時に上限未満なら必ず値を返す）。 -/
theorem loop_constant_depth (k n : Nat) (st : St) (hd : st.depth + 1 ≤ maxCallDepth) :
    eval M prog (n + 2 * k + 5) [("c", chain k)] st false (.app (.var "loop") [.var "c"]) =
      (.ok .nil, { st with depth := st.depth + 1 }) := by
  have hb := loop_body (M := M) k (n + 2) { st with depth := st.depth + 1 }
  rw [show n + 2 * k + 5 = (n + 2 * k + 4) + 1 by omega, eval.eq_6]
  rw [show n + 2 * k + 4 = (n + 2 * k + 2) + 2 by omega]
  simp only [eval.eq_3, evalList.eq_2, evalList.eq_3, lookupVar, assocGet, globalVal, prog, restoreDepth,
    bindParams, List.find?, List.map, List.zip, List.zipWith, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_nil, Option.map, List.length_cons, List.length_nil]
  simp only [show n + 2 * (k : Nat) + 2 + 2 = n + 2 + 2 * k + 2 by omega] at *
  simp [show ¬ (maxCallDepth < st.depth + 1) by omega]
  exact hb

/-- 非末尾再帰: 開始時の深さ + 長さが上限以下なら値を返し、深さも記録も元に戻る。 -/
theorem deep_ok (k n : Nat) (st : St) (h : st.depth + k ≤ maxCallDepth) :
    eval M prog (n + 3 * k + 2) [("x", chain k)] st true deepBody = (.ok .nil, st) := by
  induction k generalizing n st with
  | zero =>
    simp [eval, deepBody, arms, findArm, matchPat, chain, lookupVar, assocGet, restoreDepth, valEq, Lit.toVal]
  | succ k ih =>
    obtain ⟨d, lg⟩ := st
    have hi := ih n { depth := d + 1, log := lg } (by simp at h ⊢; omega)
    rw [show n + 3 * (k + 1) + 2 = (n + 3 * k + 2) + 3 by omega, deepBody]
    simp at h
    have hd : ¬ (maxCallDepth < d + 1) := by omega
    simp [eval.eq_9, eval.eq_3, eval.eq_7, eval.eq_6, evalList.eq_2, evalList.eq_3, arms, findArm, matchPat,
      matchObj, chain, lookupVar, assocGet, globalVal, prog, restoreDepth, bindParams, valEq, Lit.toVal, hd]
    simp only [prog] at hi
    rw [hi]

/-- 非末尾再帰: 開始時の深さ + 長さが上限を超え、少なくとも 1 回呼ぶなら depth-exceeded。 -/
theorem deep_exceeded (k n : Nat) (st : St) (h : maxCallDepth < st.depth + k) (hk : 0 < k) :
    (eval M prog (n + 3 * k + 2) [("x", chain k)] st true deepBody).1 = .error (.rt .depthExceeded) := by
  induction k generalizing n st with
  | zero => omega
  | succ k ih =>
    obtain ⟨d, lg⟩ := st
    rw [show n + 3 * (k + 1) + 2 = (n + 3 * k + 2) + 3 by omega, deepBody]
    simp at h
    by_cases hd : maxCallDepth < d + 1
    · simp [eval.eq_9, eval.eq_3, eval.eq_7, eval.eq_6, evalList.eq_2, evalList.eq_3, arms, findArm, matchPat,
        matchObj, chain, lookupVar, assocGet, globalVal, prog, restoreDepth, bindParams, valEq, Lit.toVal, hd]
    · have hk' : 0 < k := by omega
      have hi := ih n { depth := d + 1, log := lg } (by simp; omega) hk'
      simp [eval.eq_9, eval.eq_3, eval.eq_7, eval.eq_6, evalList.eq_2, evalList.eq_3, arms, findArm, matchPat,
        matchObj, chain, lookupVar, assocGet, globalVal, prog, restoreDepth, bindParams, valEq, Lit.toVal, hd]
      simp only [prog] at hi
      generalize eval M _ (n + 3 * k + 2) [("x", chain k)] { depth := d + 1, log := lg } true deepBody = A at hi ⊢
      obtain ⟨r, s⟩ := A
      simp at hi; subst hi; rfl

/-- 例: 最上位から呼ばれた本体（深さ 1）で、長さ 9999 の非末尾再帰は値を返し、10000 は depth-exceeded。
    実装で `(f 9999)` が通り `(f 10000)` が上限超過になることに対応する（§8.5 の上限 10000）。
    末尾再帰の `loop` は長さ 100 万でも値を返す。 -/
theorem deep_threshold (n : Nat) :
    eval M prog (n + 3 * 9999 + 2) [("x", chain 9999)] { depth := 1 } true deepBody = (.ok .nil, { depth := 1 }) ∧
    (eval M prog (n + 3 * 10000 + 2) [("x", chain 10000)] { depth := 1 } true deepBody).1 =
      .error (.rt .depthExceeded) :=
  ⟨deep_ok 9999 n _ (by decide), deep_exceeded 10000 n _ (by decide) (by decide)⟩

theorem loop_million (n : Nat) :
    eval M prog (n + 2 * 1000000 + 5) [("c", chain 1000000)] { depth := 0 } false (.app (.var "loop") [.var "c"]) =
      (.ok .nil, { depth := 1 }) :=
  loop_constant_depth 1000000 n {} (by decide)

end UmeLisp.TailCall
