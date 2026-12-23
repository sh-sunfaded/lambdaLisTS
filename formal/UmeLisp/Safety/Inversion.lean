import UmeLisp.Safety.Pattern
/-!
# 型付けの逆転補題と環境の補題（ステージ2）

包摂（`sub`）の連鎖は `Sub.trans` でまとめる。
-/
namespace UmeLisp

variable {Sig : TyEnv}

theorem inv_lit : ∀ {Γ e T}, HasType Sig Γ e T → ∀ {l}, e = .lit l →
    Sub l.ty T
  | _, _, _, .lit, _, he => by cases he; exact .refl _
  | _, _, _, .sub h s, _, he => (inv_lit h he).trans s
  | _, _, _, .var .., _, he => by cases he
  | _, _, _, .global .., _, he => by cases he
  | _, _, _, .prim .., _, he => by cases he
  | _, _, _, .lam .., _, he => by cases he
  | _, _, _, .app .., _, he => by cases he
  | _, _, _, .let_ .., _, he => by cases he
  | _, _, _, .ite .., _, he => by cases he
  | _, _, _, .match_ .., _, he => by cases he
  | _, _, _, .obj .., _, he => by cases he
  | _, _, _, .field .., _, he => by cases he
  | _, _, _, .fieldUnion .., _, he => by cases he
  | _, _, _, .do_ .., _, he => by cases he

theorem inv_var : ∀ {Γ e T}, HasType Sig Γ e T → ∀ {x}, e = .var x →
    (∃ t, assocGet Γ x = some t ∧ Sub t T) ∨
    (assocGet Γ x = none ∧ ∃ t, assocGet Sig x = some t ∧ Sub t T)
  | _, _, _, .var h, _, he => by cases he; exact .inl ⟨_, h, .refl _⟩
  | _, _, _, .global h1 h2, _, he => by cases he; exact .inr ⟨h1, _, h2, .refl _⟩
  | _, _, _, .sub h s, _, he => match inv_var h he with
    | .inl ⟨t, h1, h2⟩ => .inl ⟨t, h1, h2.trans s⟩
    | .inr ⟨h0, t, h1, h2⟩ => .inr ⟨h0, t, h1, h2.trans s⟩
  | _, _, _, .lit .., _, he => by cases he
  | _, _, _, .prim .., _, he => by cases he
  | _, _, _, .lam .., _, he => by cases he
  | _, _, _, .app .., _, he => by cases he
  | _, _, _, .let_ .., _, he => by cases he
  | _, _, _, .ite .., _, he => by cases he
  | _, _, _, .match_ .., _, he => by cases he
  | _, _, _, .obj .., _, he => by cases he
  | _, _, _, .field .., _, he => by cases he
  | _, _, _, .fieldUnion .., _, he => by cases he
  | _, _, _, .do_ .., _, he => by cases he

theorem inv_prim : ∀ {Γ e T}, HasType Sig Γ e T → ∀ {p}, e = .prim p →
    ∃ t, PrimTy p t ∧ Sub t T
  | _, _, _, .prim h, _, he => by cases he; exact ⟨_, h, .refl _⟩
  | _, _, _, .sub h s, _, he => let ⟨t, h1, h2⟩ := inv_prim h he; ⟨t, h1, h2.trans s⟩
  | _, _, _, .lit .., _, he => by cases he
  | _, _, _, .var .., _, he => by cases he
  | _, _, _, .global .., _, he => by cases he
  | _, _, _, .lam .., _, he => by cases he
  | _, _, _, .app .., _, he => by cases he
  | _, _, _, .let_ .., _, he => by cases he
  | _, _, _, .ite .., _, he => by cases he
  | _, _, _, .match_ .., _, he => by cases he
  | _, _, _, .obj .., _, he => by cases he
  | _, _, _, .field .., _, he => by cases he
  | _, _, _, .fieldUnion .., _, he => by cases he
  | _, _, _, .do_ .., _, he => by cases he

theorem inv_lam : ∀ {Γ e T}, HasType Sig Γ e T → ∀ {ps ret body pure}, e = .lam ps ret body pure →
    HasType Sig (paramEnv ps ++ Γ) body ret ∧ Sub (.fn (ps.map Prod.snd) ret) T
  | _, _, _, .lam h, _, _, _, _, he => by cases he; exact ⟨h, .refl _⟩
  | _, _, _, .sub h s, _, _, _, _, he => let ⟨h1, h2⟩ := inv_lam h he; ⟨h1, h2.trans s⟩
  | _, _, _, .lit .., _, _, _, _, he => by cases he
  | _, _, _, .var .., _, _, _, _, he => by cases he
  | _, _, _, .global .., _, _, _, _, he => by cases he
  | _, _, _, .prim .., _, _, _, _, he => by cases he
  | _, _, _, .app .., _, _, _, _, he => by cases he
  | _, _, _, .let_ .., _, _, _, _, he => by cases he
  | _, _, _, .ite .., _, _, _, _, he => by cases he
  | _, _, _, .match_ .., _, _, _, _, he => by cases he
  | _, _, _, .obj .., _, _, _, _, he => by cases he
  | _, _, _, .field .., _, _, _, _, he => by cases he
  | _, _, _, .fieldUnion .., _, _, _, _, he => by cases he
  | _, _, _, .do_ .., _, _, _, _, he => by cases he

theorem inv_app : ∀ {Γ e T}, HasType Sig Γ e T → ∀ {f args}, e = .app f args →
    ∃ ps r, HasType Sig Γ f (.fn ps r) ∧ HasTypeList Sig Γ args ps ∧ Sub r T
  | _, _, _, .app hf ha, _, _, he => by cases he; exact ⟨_, _, hf, ha, .refl _⟩
  | _, _, _, .sub h s, _, _, he => let ⟨ps, r, h1, h2, h3⟩ := inv_app h he; ⟨ps, r, h1, h2, h3.trans s⟩
  | _, _, _, .lit .., _, _, he => by cases he
  | _, _, _, .var .., _, _, he => by cases he
  | _, _, _, .global .., _, _, he => by cases he
  | _, _, _, .prim .., _, _, he => by cases he
  | _, _, _, .lam .., _, _, he => by cases he
  | _, _, _, .let_ .., _, _, he => by cases he
  | _, _, _, .ite .., _, _, he => by cases he
  | _, _, _, .match_ .., _, _, he => by cases he
  | _, _, _, .obj .., _, _, he => by cases he
  | _, _, _, .field .., _, _, he => by cases he
  | _, _, _, .fieldUnion .., _, _, he => by cases he
  | _, _, _, .do_ .., _, _, he => by cases he

theorem inv_let : ∀ {Γ e T}, HasType Sig Γ e T → ∀ {x rhs body}, e = .let_ x rhs body →
    ∃ t₁ t, HasType Sig Γ rhs t₁ ∧ HasType Sig ((x, t₁) :: Γ) body t ∧ Sub t T
  | _, _, _, .let_ h1 h2, _, _, _, he => by cases he; exact ⟨_, _, h1, h2, .refl _⟩
  | _, _, _, .sub h s, _, _, _, he => let ⟨a, b, h1, h2, h3⟩ := inv_let h he; ⟨a, b, h1, h2, h3.trans s⟩
  | _, _, _, .lit .., _, _, _, he => by cases he
  | _, _, _, .var .., _, _, _, he => by cases he
  | _, _, _, .global .., _, _, _, he => by cases he
  | _, _, _, .prim .., _, _, _, he => by cases he
  | _, _, _, .lam .., _, _, _, he => by cases he
  | _, _, _, .app .., _, _, _, he => by cases he
  | _, _, _, .ite .., _, _, _, he => by cases he
  | _, _, _, .match_ .., _, _, _, he => by cases he
  | _, _, _, .obj .., _, _, _, he => by cases he
  | _, _, _, .field .., _, _, _, he => by cases he
  | _, _, _, .fieldUnion .., _, _, _, he => by cases he
  | _, _, _, .do_ .., _, _, _, he => by cases he

theorem inv_ite : ∀ {Γ e T}, HasType Sig Γ e T → ∀ {c th el}, e = .ite c th el →
    ∃ t, HasType Sig Γ c .bool ∧ HasType Sig Γ th t ∧ HasType Sig Γ el t ∧ Sub t T
  | _, _, _, .ite h1 h2 h3, _, _, _, he => by cases he; exact ⟨_, h1, h2, h3, .refl _⟩
  | _, _, _, .sub h s, _, _, _, he => let ⟨t, h1, h2, h3, h4⟩ := inv_ite h he; ⟨t, h1, h2, h3, h4.trans s⟩
  | _, _, _, .lit .., _, _, _, he => by cases he
  | _, _, _, .var .., _, _, _, he => by cases he
  | _, _, _, .global .., _, _, _, he => by cases he
  | _, _, _, .prim .., _, _, _, he => by cases he
  | _, _, _, .lam .., _, _, _, he => by cases he
  | _, _, _, .app .., _, _, _, he => by cases he
  | _, _, _, .let_ .., _, _, _, he => by cases he
  | _, _, _, .match_ .., _, _, _, he => by cases he
  | _, _, _, .obj .., _, _, _, he => by cases he
  | _, _, _, .field .., _, _, _, he => by cases he
  | _, _, _, .fieldUnion .., _, _, _, he => by cases he
  | _, _, _, .do_ .., _, _, _, he => by cases he

theorem inv_match : ∀ {Γ e T}, HasType Sig Γ e T → ∀ {sc arms}, e = .match_ sc arms →
    ∃ S t, HasType Sig Γ sc S ∧ HasTypeArms Sig Γ arms S t ∧ Exhaustive S (arms.map Prod.fst) ∧ Sub t T
  | _, _, _, .match_ h1 h2 h3, _, _, he => by cases he; exact ⟨_, _, h1, h2, h3, .refl _⟩
  | _, _, _, .sub h s, _, _, he => let ⟨a, b, h1, h2, h3, h4⟩ := inv_match h he; ⟨a, b, h1, h2, h3, h4.trans s⟩
  | _, _, _, .lit .., _, _, he => by cases he
  | _, _, _, .var .., _, _, he => by cases he
  | _, _, _, .global .., _, _, he => by cases he
  | _, _, _, .prim .., _, _, he => by cases he
  | _, _, _, .lam .., _, _, he => by cases he
  | _, _, _, .app .., _, _, he => by cases he
  | _, _, _, .let_ .., _, _, he => by cases he
  | _, _, _, .ite .., _, _, he => by cases he
  | _, _, _, .obj .., _, _, he => by cases he
  | _, _, _, .field .., _, _, he => by cases he
  | _, _, _, .fieldUnion .., _, _, he => by cases he
  | _, _, _, .do_ .., _, _, he => by cases he

theorem inv_obj : ∀ {Γ e T}, HasType Sig Γ e T → ∀ {fs}, e = .obj fs →
    ∃ ts, (fs.map Prod.fst).Nodup ∧ HasTypeList Sig Γ (fs.map Prod.snd) ts ∧
      Sub (.obj (objOf ((fs.map Prod.fst).zip ts))) T
  | _, _, _, .obj h1 h2, _, he => by cases he; exact ⟨_, h1, h2, .refl _⟩
  | _, _, _, .sub h s, _, he => let ⟨ts, h1, h2, h3⟩ := inv_obj h he; ⟨ts, h1, h2, h3.trans s⟩
  | _, _, _, .lit .., _, he => by cases he
  | _, _, _, .var .., _, he => by cases he
  | _, _, _, .global .., _, he => by cases he
  | _, _, _, .prim .., _, he => by cases he
  | _, _, _, .lam .., _, he => by cases he
  | _, _, _, .app .., _, he => by cases he
  | _, _, _, .let_ .., _, he => by cases he
  | _, _, _, .ite .., _, he => by cases he
  | _, _, _, .match_ .., _, he => by cases he
  | _, _, _, .field .., _, he => by cases he
  | _, _, _, .fieldUnion .., _, he => by cases he
  | _, _, _, .do_ .., _, he => by cases he

theorem inv_field : ∀ {Γ e T}, HasType Sig Γ e T → ∀ {o name}, e = .field o name →
    (∃ tfs t, HasType Sig Γ o (.obj tfs) ∧ assocGet tfs name = some t ∧ Sub t T) ∨
    (∃ (tfss : List (List (String × Ty))) (t : Ty), HasType Sig Γ o (.union (tfss.map Ty.obj)) ∧
      (∀ tfs ∈ tfss, assocGet tfs name = some t) ∧ Sub t T)
  | _, _, _, .field h1 h2, _, _, he => by cases he; exact .inl ⟨_, _, h1, h2, .refl _⟩
  | _, _, _, .fieldUnion h1 h2, _, _, he => by cases he; exact .inr ⟨_, _, h1, h2, .refl _⟩
  | _, _, _, .sub h s, _, _, he => match inv_field h he with
    | .inl ⟨a, b, h1, h2, h3⟩ => .inl ⟨a, b, h1, h2, h3.trans s⟩
    | .inr ⟨a, b, h1, h2, h3⟩ => .inr ⟨a, b, h1, h2, h3.trans s⟩
  | _, _, _, .lit .., _, _, he => by cases he
  | _, _, _, .var .., _, _, he => by cases he
  | _, _, _, .global .., _, _, he => by cases he
  | _, _, _, .prim .., _, _, he => by cases he
  | _, _, _, .lam .., _, _, he => by cases he
  | _, _, _, .app .., _, _, he => by cases he
  | _, _, _, .let_ .., _, _, he => by cases he
  | _, _, _, .ite .., _, _, he => by cases he
  | _, _, _, .match_ .., _, _, he => by cases he
  | _, _, _, .obj .., _, _, he => by cases he
  | _, _, _, .do_ .., _, _, he => by cases he

theorem inv_do : ∀ {Γ e T}, HasType Sig Γ e T → ∀ {binds body}, e = .do_ binds body →
    ∃ Γ' t e, HasTypeDo Sig Γ binds e Γ' ∧ HasType Sig Γ' body (.res t e) ∧ Sub (.res t e) T
  | _, _, _, .do_ h1 h2, _, _, he => by cases he; exact ⟨_, _, _, h1, h2, .refl _⟩
  | _, _, _, .sub h s, _, _, he => let ⟨a, b, c, h1, h2, h3⟩ := inv_do h he; ⟨a, b, c, h1, h2, h3.trans s⟩
  | _, _, _, .lit .., _, _, he => by cases he
  | _, _, _, .var .., _, _, he => by cases he
  | _, _, _, .global .., _, _, he => by cases he
  | _, _, _, .prim .., _, _, he => by cases he
  | _, _, _, .lam .., _, _, he => by cases he
  | _, _, _, .app .., _, _, he => by cases he
  | _, _, _, .let_ .., _, _, he => by cases he
  | _, _, _, .ite .., _, _, he => by cases he
  | _, _, _, .match_ .., _, _, he => by cases he
  | _, _, _, .obj .., _, _, he => by cases he
  | _, _, _, .field .., _, _, he => by cases he
  | _, _, _, .fieldUnion .., _, _, he => by cases he

theorem inv_effectCall : ∀ {Γ e T}, HasType Sig Γ e T → ∀ {host eff args}, e = .effectCall host eff args →
    False
  | _, _, _, .sub h s, _, _, _, he => inv_effectCall h he
  | _, _, _, .lit .., _, _, _, he => by cases he
  | _, _, _, .var .., _, _, _, he => by cases he
  | _, _, _, .global .., _, _, _, he => by cases he
  | _, _, _, .prim .., _, _, _, he => by cases he
  | _, _, _, .lam .., _, _, _, he => by cases he
  | _, _, _, .app .., _, _, _, he => by cases he
  | _, _, _, .let_ .., _, _, _, he => by cases he
  | _, _, _, .ite .., _, _, _, he => by cases he
  | _, _, _, .match_ .., _, _, _, he => by cases he
  | _, _, _, .obj .., _, _, _, he => by cases he
  | _, _, _, .field .., _, _, _, he => by cases he
  | _, _, _, .fieldUnion .., _, _, _, he => by cases he
  | _, _, _, .do_ .., _, _, _, he => by cases he

/-! ## 部分型の逆転 -/

theorem sub_fn_inv {ps qs : List Ty} {r r' : Ty} (h : Sub (.fn ps r) (.fn qs r')) :
    ps.length = qs.length ∧ (∀ i (h₁ : i < ps.length) (h₂ : i < qs.length), Sub qs[i] ps[i]) ∧ Sub r r' := by
  cases h with
  | refl => exact ⟨rfl, fun i _ _ => .refl _, .refl _⟩
  | fn h1 h2 h3 => exact ⟨h1, h2, h3⟩

theorem sub_res_inv {o e o' e' : Ty} (h : Sub (.res o e) (.res o' e')) : Sub o o' ∧ Sub e e' := by
  cases h with
  | refl => exact ⟨.refl _, .refl _⟩
  | res h1 h2 => exact ⟨h1, h2⟩

theorem sub_arr_inv {a b : Ty} (h : Sub (.arr a) (.arr b)) : Sub a b := by
  cases h with
  | refl => exact .refl _
  | arr h => exact h

/-! ## 環境 -/

theorem envTy_lookup : ∀ {env : Env} {Γ : TyEnv}, EnvTy Sig env Γ → ∀ {x t}, assocGet Γ x = some t →
    ∃ v, assocGet env x = some v ∧ ValTy Sig v t
  | _, _, .nil, _, _, h => by simp [assocGet] at h
  | _, _, .cons (x := y) hv hrest, x, t, h => by
    simp only [assocGet] at h ⊢
    split at h
    · cases h; rename_i heq; simp [heq]; exact hv
    · rename_i hne; simp [hne]; exact envTy_lookup hrest h

theorem envTy_lookup_none : ∀ {env : Env} {Γ : TyEnv}, EnvTy Sig env Γ → ∀ {x}, assocGet Γ x = none →
    assocGet env x = none
  | _, _, .nil, _, _ => rfl
  | _, _, .cons (x := y) _ hrest, x, h => by
    simp only [assocGet] at h ⊢
    split at h
    · cases h
    · rename_i hne; simp [hne]; exact envTy_lookup_none hrest h

theorem envTy_append : ∀ {a : Env} {A : TyEnv} {b : Env} {B : TyEnv},
    EnvTy Sig a A → EnvTy Sig b B → EnvTy Sig (a ++ b) (A ++ B)
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .cons hv ha, hb => .cons hv (envTy_append ha hb)

theorem envTy_reverse : ∀ {a : Env} {A : TyEnv}, EnvTy Sig a A → EnvTy Sig a.reverse A.reverse
  | _, _, .nil => .nil
  | _, _, .cons hv ha => by
    simp only [List.reverse_cons]
    exact envTy_append (envTy_reverse ha) (.cons hv .nil)

theorem envTy_zip : ∀ {ps : List (String × Ty)} {args : List Val},
    ValsTy Sig args (ps.map Prod.snd) → EnvTy Sig ((ps.map Prod.fst).zip args) ps
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (x, t) :: ps, v :: args, h => by
    cases h with
    | cons hv hrest => exact .cons hv (envTy_zip hrest)

theorem envTy_bindParams {ps : List (String × Ty)} {args : List Val}
    (h : ValsTy Sig args (ps.map Prod.snd)) : EnvTy Sig (bindParams ps args) (paramEnv ps) :=
  envTy_reverse (envTy_zip h)

theorem valsTy_length : ∀ {vs : List Val} {ts : List Ty}, ValsTy Sig vs ts → vs.length = ts.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [valsTy_length h]

theorem valsTy_sub : ∀ {vs : List Val} {qs ps : List Ty}, ValsTy Sig vs qs → qs.length = ps.length →
    (∀ i (h₁ : i < ps.length) (h₂ : i < qs.length), Sub qs[i] ps[i]) → ValsTy Sig vs ps
  | _, [], [], .nil, _, _ => .nil
  | _, [], _ :: _, _, h, _ => by simp at h
  | _, _ :: _, [], _, h, _ => by simp at h
  | _, q :: qs, p :: ps, .cons hv hrest, hlen, hsub =>
    .cons (.sub hv (hsub 0 (by simp) (by simp)))
      (valsTy_sub hrest (by simpa using hlen) (fun i h₁ h₂ => by
        have := hsub (i + 1) (by simpa using h₁) (by simpa using h₂)
        simpa using this))

theorem valsTy_mem : ∀ {vs : List Val} {t : Ty} {n : Nat}, ValsTy Sig vs (List.replicate n t) →
    ∀ v ∈ vs, ValTy Sig v t
  | [], _, _, _, _, h => by cases h
  | _ :: _, _, 0, h, _, _ => by cases h
  | v :: vs, t, n + 1, .cons hv hrest, w, hw => by
    cases hw with
    | head => exact hv
    | tail _ hw' => exact valsTy_mem hrest w hw'

end UmeLisp
