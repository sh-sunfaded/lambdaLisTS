import UmeLisp.Safety.Inversion
/-!
# 型安全性の道具（ステージ2）

`SafeR Q r`: 評価結果 r は「値なら Q を満たし、型の誤り（wrong）ではない」。
許される実行時エラー（rt）と燃料切れ（timeout）は満たすとみなす。
-/
namespace UmeLisp

def SafeR {α : Type} (Q : α → Prop) : Except Halt α → Prop
  | .ok a => Q a
  | .error (.wrong _) => False
  | .error _ => True

theorem SafeR.mono {α : Type} {Q R : α → Prop} {x : Except Halt α} (h : ∀ a, Q a → R a) (hx : SafeR Q x) :
    SafeR R x := by
  cases x with
  | ok a => exact h a hx
  | error e => cases e <;> simp_all [SafeR]

theorem SafeR.err {α β : Type} {Q : α → Prop} {R : β → Prop} {h : Halt} (hx : SafeR Q (.error h)) :
    SafeR R (.error h) := by
  cases h <;> simp_all [SafeR]

theorem SafeR.rt {α : Type} {Q : α → Prop} {e : RtErr} : SafeR Q (.error (.rt e)) := trivial
theorem SafeR.timeout {α : Type} {Q : α → Prop} : SafeR Q (.error .timeout) := trivial
theorem SafeR.ok {α : Type} {Q : α → Prop} {a : α} (h : Q a) : SafeR Q (.ok a) := h

/-- `SafeR` が成り立つなら wrong ではない（進行）。 -/
theorem SafeR.not_wrong {α : Type} {Q : α → Prop} {x : Except Halt α} (h : SafeR Q x) :
    ∀ m, x ≠ .error (.wrong m) := by
  intro m heq; subst heq; exact h

theorem restoreDepth_fst {α : Type} (st : St) (r : Res α) : (restoreDepth st r).1 = r.1 := rfl

/-- プログラムのシグネチャ。 -/
abbrev PSig (P : Prog) : TyEnv := P.map Defn.sig

variable {Sig : TyEnv}

theorem lit_valTy (l : Lit) : ValTy Sig l.toVal l.ty := by
  cases l <;> first | exact .num _ | exact .dec _ | exact .str _ | exact .bool _ | exact .nil

/-! ## obj の値の型付け -/

inductive FieldsTy (Sig : TyEnv) : List (String × Val) → List (String × Ty) → Prop where
  | nil : FieldsTy Sig [] []
  | cons {k v t o ot} : ValTy Sig v t → FieldsTy Sig o ot → FieldsTy Sig ((k, v) :: o) ((k, t) :: ot)

theorem fieldsTy_zip : ∀ {names : List String} {vs : List Val} {ts : List Ty},
    ValsTy Sig vs ts → FieldsTy Sig (names.zip vs) (names.zip ts)
  | [], _, _, _ => by simp; exact .nil
  | _ :: _, [], [], .nil => by simp; exact .nil
  | n :: names, v :: vs, t :: ts, .cons hv hrest => by simp; exact .cons hv (fieldsTy_zip hrest)

theorem fieldsTy_insert : ∀ {o : List (String × Val)} {ot : List (String × Ty)} {k : String} {v : Val} {t : Ty},
    FieldsTy Sig o ot → ValTy Sig v t → FieldsTy Sig (assocInsert o (k, v)) (assocInsert ot (k, t))
  | _, _, _, _, _, .nil, hv => by simp [assocInsert]; exact .cons hv .nil
  | _, _, k, _, _, .cons (k := k') hv' hrest, hv => by
    simp only [assocInsert]
    split
    · exact .cons hv hrest
    · split
      · exact .cons hv (.cons hv' hrest)
      · exact .cons hv' (fieldsTy_insert hrest hv)

theorem fieldsTy_foldl : ∀ {kvs : List (String × Val)} {kts : List (String × Ty)}
    {acc : List (String × Val)} {acct : List (String × Ty)},
    FieldsTy Sig acc acct → FieldsTy Sig kvs kts →
    FieldsTy Sig (kvs.foldl assocInsert acc) (kts.foldl assocInsert acct)
  | _, _, _, _, ha, .nil => ha
  | _, _, _, _, ha, .cons hv hrest => by
    simp only [List.foldl]
    exact fieldsTy_foldl (fieldsTy_insert ha hv) hrest

theorem fieldsTy_get : ∀ {o : List (String × Val)} {ot : List (String × Ty)},
    FieldsTy Sig o ot → ∀ {k t}, assocGet ot k = some t → ∃ w, assocGet o k = some w ∧ ValTy Sig w t
  | _, _, .nil, _, _, h => by simp [assocGet] at h
  | _, _, .cons (k := k') hv hrest, k, t, h => by
    simp only [assocGet] at h ⊢
    split at h
    · cases h; rename_i heq; simp [heq]; exact hv
    · rename_i hne; simp [hne]; exact fieldsTy_get hrest h

theorem obj_valTy {names : List String} {vs : List Val} {ts : List Ty} (h : ValsTy Sig vs ts) :
    ValTy Sig (.obj (objOf (names.zip vs))) (.obj (objOf (names.zip ts))) := by
  have hf : FieldsTy Sig (objOf (names.zip vs)) (objOf (names.zip ts)) :=
    fieldsTy_foldl .nil (fieldsTy_zip h)
  refine .obj (fun k t ht => ?_) (fun k t w ht hw => ?_)
  · obtain ⟨w, hw, _⟩ := fieldsTy_get hf ht; simp [hw]
  · obtain ⟨w', hw', hv⟩ := fieldsTy_get hf ht; rw [hw] at hw'; cases hw'; exact hv

/-! ## グローバル（defn）の参照 -/

theorem global_valTy {P : Prog} (hP : ProgTy P) {x : String} {t : Ty} (h : assocGet (PSig P) x = some t) :
    ∃ v, globalVal P x = some v ∧ ValTy (PSig P) v t := by
  have key : ∀ Q : Prog, (∀ d ∈ Q, d ∈ P) → assocGet (Q.map Defn.sig) x = some t →
      ∃ v, (Q.find? (fun d => d.name == x)).map (fun d => Val.clo [] d.params d.body (some d.name)) = some v ∧
        ValTy (PSig P) v t := by
    intro Q
    induction Q with
    | nil => intro _ h; simp [assocGet] at h
    | cons d Q ih =>
      intro hsub h
      simp only [List.map, assocGet, Defn.sig] at h
      split at h
      · rename_i heq
        cases h
        refine ⟨Val.clo [] d.params d.body (some d.name), by simp [List.find?, heq], ?_⟩
        have hb := hP.body d (hsub d (by simp))
        exact .clo .nil (by simpa using hb)
      · rename_i hne
        have : (d.name == x) = false := by simp [hne]
        simp only [List.find?, this]
        exact ih (fun d' hd' => hsub d' (by simp [hd'])) h
  exact key P (fun d hd => hd) h

/-! ## match のアーム -/

theorem arms_mem {Γ : TyEnv} {S t : Ty} : ∀ {arms : List (Pat × Expr)}, HasTypeArms Sig Γ arms S t →
    ∀ {p body}, (p, body) ∈ arms → ∃ Δ, PatTy p S [] Δ ∧ HasType Sig (Δ ++ Γ) body t
  | _, .nil, _, _, h => by cases h
  | _, .cons hp hb hrest, _, _, h => by
    cases h with
    | head => exact ⟨_, hp, hb⟩
    | tail _ h' => exact arms_mem hrest h'

theorem hasTypeList_length {Γ : TyEnv} : ∀ {es : List Expr} {ts : List Ty},
    HasTypeList Sig Γ es ts → es.length = ts.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [hasTypeList_length h]

end UmeLisp
