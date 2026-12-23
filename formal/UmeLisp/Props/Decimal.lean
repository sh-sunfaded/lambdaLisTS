import UmeLisp.Semantics.Decimal
/-!
# decimal の性質（ステージ4、仕様 §11.2）

`Semantics/Decimal.lean` のモデル（Scala `lists.util.Decimal` と JS `$dec_*` に対応）について:

- 丸め `roundHalfAway` は「最も近い整数、ちょうど半分なら絶対値が大きい方」
- 演算の結果は常に i128 の範囲内。範囲外になる場合だけ decimal-overflow
- decimal-division-by-zero は除数が 0 のときだけ
- 乗除算は符号について奇関数（half-away 丸めなので -x の結果は x の結果の符号反転）
- 中間結果は i128 に収まらないことがある（仕様の「i128/BigInt ビット一致」の読み方に関わる）
-/
namespace UmeLisp.Decimal

-- if_pos / if_neg は Lean 4.37 で非推奨の警告が出るが、意味は同じなのでそのまま使う。
set_option linter.deprecated false

/-! ## 丸め -/

theorem roundHalfAway_bounds {num den : Nat} (h : 0 < den) :
    2 * den * roundHalfAway num den ≤ 2 * num + den ∧
    2 * num + den < 2 * den * (roundHalfAway num den + 1) := by
  simp only [roundHalfAway]
  have hdm := Nat.div_add_mod num den
  have hr := Nat.mod_lt num h
  generalize num / den = q at hdm ⊢
  generalize num % den = r at hdm hr ⊢
  have e0 : 2 * den * q = 2 * (den * q) := Nat.mul_assoc 2 den q
  have e1 : 2 * den * (q + 1) = 2 * (den * q) + 2 * den := by rw [Nat.mul_add, Nat.mul_one, e0]
  have e2 : 2 * den * (q + 1 + 1) = 2 * (den * q) + 4 * den := by
    rw [Nat.mul_add, Nat.mul_one, e1]; omega
  split <;> rename_i hc
  · rw [e1, e2]; omega
  · rw [e0, e1]; omega

/-- 丸めの閉じた式: `⌊(2·num + den) / (2·den)⌋`（正の数での四捨五入）。 -/
theorem roundHalfAway_eq {num den : Nat} (h : 0 < den) :
    roundHalfAway num den = (2 * num + den) / (2 * den) := by
  obtain ⟨h1, h2⟩ := roundHalfAway_bounds (num := num) h
  symm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm _ (2 * den)]; exact h1
  · rw [Nat.mul_comm _ (2 * den)]; exact h2

/-- 最も近い整数: 誤差は除数の半分以下（下側は半分未満）。 -/
theorem roundHalfAway_nearest {num den : Nat} (h : 0 < den) :
    2 * (den * roundHalfAway num den) ≤ 2 * num + den ∧
    2 * num < 2 * (den * roundHalfAway num den) + den := by
  obtain ⟨h1, h2⟩ := roundHalfAway_bounds (num := num) h
  generalize roundHalfAway num den = q at h1 h2 ⊢
  have e0 : 2 * den * q = 2 * (den * q) := Nat.mul_assoc 2 den q
  have e1 : 2 * den * (q + 1) = 2 * (den * q) + 2 * den := by rw [Nat.mul_add, Nat.mul_one, e0]
  rw [e0] at h1; rw [e1] at h2
  constructor <;> omega

/-- 割り切れるときは丸めない。 -/
theorem roundHalfAway_exact {den k : Nat} (h : 0 < den) : roundHalfAway (k * den) den = k := by
  rw [roundHalfAway_eq h]
  have e' : k * (2 * den) = 2 * (k * den) := Nat.mul_left_comm k 2 den
  have e : (k + 1) * (2 * den) = 2 * (k * den) + 2 * den := by rw [Nat.add_mul, Nat.one_mul, e']
  apply Nat.div_eq_of_lt_le
  · rw [e']; omega
  · rw [e]; omega

/-- ちょうど半分は絶対値が大きい方（away from zero）に丸める。 -/
theorem roundHalfAway_tie {num den k : Nat} (h : 0 < den) (ht : 2 * num = (2 * k + 1) * den) :
    roundHalfAway num den = k + 1 := by
  have e1 : (2 * k + 1) * den = 2 * (k * den) + den := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have e2 : (k + 1) * (2 * den) = 2 * (k * den) + 2 * den := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm]
  have e : 2 * num + den = (k + 1) * (2 * den) := by omega
  rw [roundHalfAway_eq h, e, Nat.mul_div_cancel _ (by omega)]

/-- 単調性。 -/
theorem roundHalfAway_mono {a b den : Nat} (h : 0 < den) (hab : a ≤ b) :
    roundHalfAway a den ≤ roundHalfAway b den := by
  rw [roundHalfAway_eq h, roundHalfAway_eq h]
  exact Nat.div_le_div_right (by omega)

theorem roundHalfAway_zero {den : Nat} (h : 0 < den) : roundHalfAway 0 den = 0 := by
  have := roundHalfAway_exact (k := 0) h
  simpa using this

/-! ## 範囲と誤り -/

theorem check_ok {x y : Int} : check x = .ok y ↔ y = x ∧ inRange x = true := by
  unfold check
  by_cases h : inRange x = true
  · rw [if_pos h]
    exact ⟨fun h' => by cases h'; exact ⟨rfl, h⟩, fun ⟨h', _⟩ => by rw [h']⟩
  · rw [if_neg h]
    exact ⟨(fun h' => by cases h'), fun ⟨_, h'⟩ => absurd h' h⟩

theorem check_err {x : Int} {e : Err} : check x = .error e ↔ e = .overflow ∧ inRange x = false := by
  unfold check
  by_cases h : inRange x = true
  · rw [if_pos h]
    exact ⟨(fun h' => by cases h'), fun ⟨_, h'⟩ => by rw [h] at h'; cases h'⟩
  · rw [if_neg h]
    have h2 : inRange x = false := by simpa using h
    exact ⟨fun h' => by cases h'; exact ⟨rfl, h2⟩, fun ⟨h', _⟩ => by rw [h']⟩

theorem check_inRange {x y : Int} (h : check x = .ok y) : inRange y = true := by
  obtain ⟨rfl, h⟩ := check_ok.mp h; exact h

theorem signed_inRange {neg : Bool} {q : Nat} {y : Int} (h : signed neg q = .ok y) : inRange y = true :=
  check_inRange h

theorem signed_not_divZero {neg : Bool} {q : Nat} : signed neg q ≠ .error .divZero := by
  intro h; simp [signed, check_err] at h

/-- 演算の結果は必ず i128 の範囲に入る。 -/
theorem add_inRange {a b c : Int} (h : add a b = .ok c) : inRange c = true := check_inRange h
theorem sub_inRange {a b c : Int} (h : sub a b = .ok c) : inRange c = true := check_inRange h
theorem mul_inRange {a b c : Int} (h : mul a b = .ok c) : inRange c = true := signed_inRange h
theorem div_inRange {a b c : Int} (h : div a b = .ok c) : inRange c = true := by
  unfold div at h; split at h
  · cases h
  · exact signed_inRange h

/-- 加減算は正確（丸めなし）。範囲外だけが decimal-overflow。 -/
theorem add_spec (a b : Int) :
    (add a b = .ok (a + b) ∧ inRange (a + b) = true) ∨ (add a b = .error .overflow ∧ inRange (a + b) = false) := by
  unfold add check; split <;> simp_all

theorem sub_spec (a b : Int) :
    (sub a b = .ok (a - b) ∧ inRange (a - b) = true) ∨ (sub a b = .error .overflow ∧ inRange (a - b) = false) := by
  unfold sub check; split <;> simp_all

theorem add_comm' (a b : Int) : add a b = add b a := by simp [add, Int.add_comm]

/-- decimal-division-by-zero は除数が 0 のときだけ。 -/
theorem div_divZero_iff {a b : Int} : div a b = .error .divZero ↔ b = 0 := by
  unfold div; split
  · simp_all
  · simp_all [signed_not_divZero]

theorem add_not_divZero (a b : Int) : add a b ≠ .error .divZero := by simp [add, check_err]
theorem sub_not_divZero (a b : Int) : sub a b ≠ .error .divZero := by simp [sub, check_err]
theorem mul_not_divZero (a b : Int) : mul a b ≠ .error .divZero := signed_not_divZero

/-! ## 乗除算の代数的な性質 -/

theorem S_pos : 0 < S := by decide

theorem mul_comm' (a b : Int) : mul a b = mul b a := by
  simp only [mul, Nat.mul_comm a.natAbs, Int.mul_comm a.sign]

theorem S_natAbs : (S : Int).natAbs = S := Int.natAbs_natCast S
theorem S_sign : (S : Int).sign = 1 := Int.sign_eq_one_of_pos (by have := S_pos; omega)

theorem signed_self (a : Int) : signed (decide (a.sign * 1 < 0)) a.natAbs = check a := by
  simp only [signed]
  congr 1
  rcases Int.lt_trichotomy a 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; simp; omega
  · subst h; rfl
  · rw [Int.sign_eq_one_of_pos h]; simp; omega

/-- 1.0d（スケール済みで S）を掛けても値は変わらない。 -/
theorem mul_one' (a : Int) : mul a (S : Int) = check a := by
  unfold mul
  rw [S_sign, S_natAbs, roundHalfAway_exact S_pos]
  exact signed_self a

/-- 1.0d で割っても値は変わらない。 -/
theorem div_one' (a : Int) : div a (S : Int) = check a := by
  have hne : (S : Int) ≠ 0 := by have := S_pos; omega
  unfold div
  simp only [hne, ↓reduceIte]; rw [S_sign, S_natAbs, roundHalfAway_exact S_pos]
  exact signed_self a

theorem signed_neg_flip {neg : Bool} {q : Nat} {c c' : Int} (h : signed neg q = .ok c)
    (h' : signed (!neg) q = .ok c') : c' = -c := by
  simp only [signed, check_ok] at h h'
  obtain ⟨rfl, -⟩ := h; obtain ⟨rfl, -⟩ := h'
  cases neg <;> simp

theorem sign_mul_lt_neg_left {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) :
    (decide ((-a).sign * b.sign < 0)) = !(decide (a.sign * b.sign < 0)) := by
  rw [Int.sign_neg]
  rcases Int.lt_trichotomy a 0 with h | h | h
  · rcases Int.lt_trichotomy b 0 with h' | h' | h'
    · rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg h']; decide
    · exact absurd h' hb
    · rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_one_of_pos h']; decide
  · exact absurd h ha
  · rcases Int.lt_trichotomy b 0 with h' | h' | h'
    · rw [Int.sign_eq_one_of_pos h, Int.sign_eq_neg_one_of_neg h']; decide
    · exact absurd h' hb
    · rw [Int.sign_eq_one_of_pos h, Int.sign_eq_one_of_pos h']; decide

theorem mul_zero_left (b : Int) : mul 0 b = .ok 0 := by
  simp only [mul, Int.natAbs_zero, Nat.zero_mul, roundHalfAway_zero S_pos, signed]
  split <;> rfl

/-- 乗算は左の符号について奇関数（half-away 丸めのため、-x の結果は x の結果の符号反転）。 -/
theorem mul_neg_left {a b c c' : Int} (h : mul a b = .ok c) (h' : mul (-a) b = .ok c') : c' = -c := by
  by_cases ha : a = 0
  · subst ha
    rw [mul_zero_left] at h; rw [Int.neg_zero, mul_zero_left] at h'
    cases h; cases h'; rfl
  by_cases hb : b = 0
  · subst hb
    rw [mul_comm', mul_zero_left] at h h'
    cases h; cases h'; rfl
  unfold mul at h h'
  rw [Int.natAbs_neg, sign_mul_lt_neg_left ha hb] at h'
  exact signed_neg_flip h h'

/-- 乗算は右の符号についても奇関数。 -/
theorem mul_neg_right {a b c c' : Int} (h : mul a b = .ok c) (h' : mul a (-b) = .ok c') : c' = -c := by
  rw [mul_comm'] at h h'; exact mul_neg_left h h'

/-- 除算は被除数の符号について奇関数。 -/
theorem div_neg_left {a b c c' : Int} (h : div a b = .ok c) (h' : div (-a) b = .ok c') : c' = -c := by
  have hb : b ≠ 0 := by intro hb; subst hb; simp [div] at h
  by_cases ha : a = 0
  · subst ha
    simp only [div, hb, ↓reduceIte, Int.natAbs_zero, Nat.zero_mul, Int.neg_zero,
      roundHalfAway_zero (Int.natAbs_pos.mpr hb), signed] at h h'
    rw [h] at h'; cases h'
    split at h <;> simp [check_ok] at h <;> omega
  unfold div at h h'
  simp only [hb, ↓reduceIte] at h h'
  rw [Int.natAbs_neg, sign_mul_lt_neg_left ha hb] at h'
  exact signed_neg_flip h h'

/-! ## 中間結果の大きさ（仕様の読み方） -/

/-- 両辺と結果は i128 の範囲内なのに、積そのものは i128 を超える例。
    中間結果を i128 で計算する実装は仕様の結果と一致しない。 -/
theorem intermediate_exceeds_i128 :
    inRange (10 ^ 28) = true ∧ mul (10 ^ 28) (10 ^ 28) = .ok (10 ^ 38) ∧ inRange ((10 : Int) ^ 28 * 10 ^ 28) = false :=
  ⟨by decide, rfl, by decide⟩

end UmeLisp.Decimal
