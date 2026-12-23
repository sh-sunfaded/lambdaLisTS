import UmeLisp.Safety.Canon
/-!
# パターン照合の健全性（ステージ2）

- `Refutes` が示せるなら、その型の値には照合が失敗する
- `PatTy` が付くなら、照合で得た束縛は型付き環境になる
- 網羅性の前提があれば、どれかのアームが選ばれる
-/
namespace UmeLisp

variable {Sig : TyEnv} {M : Model}

theorem toShape : ∀ {v : Val} {T : Ty}, ValTy Sig v T → VShape v T
  | _, _, .num x => .num x
  | _, _, .dec x => .dec x
  | _, _, .str s => .str s
  | _, _, .bool b => .bool b
  | _, _, .nil => .nil
  | _, _, .arr hxs => .arr (fun x hx => toShape (hxs x hx))
  | _, _, .obj hk hf => .obj hk (fun k t w ht hw => toShape (hf k t w ht hw))
  | _, _, .ok h => .ok (toShape h)
  | _, _, .err h => .err (toShape h)
  | _, _, .clo _ _ => .clo
  | _, _, .prim hp => by obtain ⟨_, _, rfl⟩ := primTy_fn hp; exact .prim
  | _, _, .hostFn _ => .hostFn
  | _, _, .sub h s => .sub (toShape h) s

theorem any_attach_false {ms : List Ty} {f : Ty → Bool}
    (h : (ms.attach.any fun ⟨m, _⟩ => f m) = false) : ∀ m ∈ ms, f m = false := by
  intro m hm
  simp at h
  exact h m hm

theorem litFits_sound (l : Lit) : ∀ (t : Ty) {v : Val}, litFits l t = false → ValTy Sig v t →
    valEq M l.toVal v = false
  | .union ms, v, hf, hv => by
    obtain ⟨m, hm, hvm⟩ := canon' hv
    have : litFits l m = false := by
      cases l <;> (simp only [litFits] at hf; exact any_attach_false hf m hm)
    exact litFits_sound l m this hvm
  | .num, v, hf, hv => by
    obtain ⟨x, rfl⟩ := canon' hv
    cases l <;> simp_all [litFits, Lit.toVal, valEq]
  | .dec, v, hf, hv => by
    obtain ⟨x, rfl⟩ := canon' hv
    cases l <;> simp_all [litFits, Lit.toVal, valEq]
  | .str, v, hf, hv => by
    obtain ⟨x, rfl⟩ := canon' hv
    cases l <;> simp_all [litFits, Lit.toVal, valEq]
  | .lit s, v, hf, hv => by
    have h := canon' hv
    simp only [Canon] at h
    subst h
    cases l <;> simp_all [litFits, Lit.toVal, valEq]
  | .bool, v, hf, hv => by
    obtain ⟨x, rfl⟩ := canon' hv
    cases l <;> simp_all [litFits, Lit.toVal, valEq]
  | .nil, v, hf, hv => by
    have h := canon' hv
    simp only [Canon] at h
    subst h
    cases l <;> simp_all [litFits, Lit.toVal, valEq]
  | .arr _, v, _, hv => by
    obtain ⟨_, rfl, _⟩ := canon' hv
    cases l <;> simp [Lit.toVal, valEq]
  | .obj _, v, _, hv => by
    obtain ⟨_, rfl, _⟩ := canon' hv
    cases l <;> simp [Lit.toVal, valEq]
  | .res _ _, v, _, hv => by
    rcases canon' hv with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> cases l <;> simp [Lit.toVal, valEq]
  | .fn _ _, v, _, hv => by
    rcases canon' hv with ⟨_, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
      cases l <;> simp [Lit.toVal, valEq]
termination_by t => t.size
decreasing_by
  have := Ty.size_mem hm
  simp [Ty.size]; omega

/-- obj でない値には obj パターンが合わない。 -/
theorem matchPat_obj_nonobj {fs : List (String × Pat)} {v : Val} {bs : Env}
    (h : ∀ o, v ≠ .obj o) : matchPat M (.obj fs) v bs = none := by
  cases v <;> simp_all [matchPat]

theorem matchPat_arr_nonarr {ps : List Pat} {v : Val} {bs : Env}
    (h : ∀ xs, v ≠ .arr xs) : matchPat M (.arr ps) v bs = none := by
  cases v <;> simp_all [matchPat]

/-- t が obj でも union でもなければ、t の値は obj ではない。 -/
theorem not_obj_of_notObjUnion {t : Ty} {v : Val} (ht : t.notObjUnion = true) (hv : ValTy Sig v t) :
    ∀ o, v ≠ .obj o := by
  intro o heq
  subst heq
  have h := canon' hv
  cases t <;> simp [Ty.notObjUnion] at ht <;> simp [Canon] at h
  all_goals
    first
    | (rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h)
    | (rcases h with ⟨_, _, _, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h)

theorem not_arr_of_notArrUnion {t : Ty} {v : Val} (ht : t.notArrUnion = true) (hv : ValTy Sig v t) :
    ∀ xs, v ≠ .arr xs := by
  intro xs heq
  subst heq
  have h := canon' hv
  cases t <;> simp [Ty.notArrUnion] at ht <;> simp [Canon] at h
  all_goals
    first
    | (rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h)
    | (rcases h with ⟨_, _, _, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h)

theorem matchObj_none {fs : List (String × Pat)} {o : List (String × Val)} {k : String} {p : Pat}
    {w : Val} (hmem : (k, p) ∈ fs) (hw : assocGet o k = some w)
    (hp : ∀ bs, matchPat M p w bs = none) : ∀ bs, matchObj M fs o bs = none := by
  induction fs with
  | nil => cases hmem
  | cons hd rest ih =>
    obtain ⟨k', p'⟩ := hd
    intro bs
    simp only [matchObj]
    cases hmem with
    | head => simp [hw, hp]
    | tail _ hmem' =>
      split
      · rename_i w' _
        cases h1 : matchPat M p' w' bs with
        | none => simp
        | some bs' => simpa [h1] using ih hmem' bs'
      · rfl

theorem matchArr_none {p : Pat} {t : Ty} : ∀ {ps : List Pat} {xs : List Val},
    p ∈ ps → ps.length = xs.length → (∀ x ∈ xs, ValTy Sig x t) →
    (∀ w, ValTy Sig w t → ∀ bs, matchPat M p w bs = none) → ∀ bs, matchArr M ps xs bs = none
  | [], _, hmem, _, _, _ => by cases hmem
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | p' :: ps, x :: xs, hmem, hlen, hxs, hp => by
    intro bs
    simp only [matchArr]
    cases hmem with
    | head => simp [hp x (hxs x (by simp)) bs]
    | tail _ hmem' =>
      cases h1 : matchPat M p' x bs with
      | none => simp
      | some bs' =>
        simpa [h1] using
          matchArr_none hmem' (by simpa using hlen) (fun y hy => hxs y (by simp [hy])) hp bs'

theorem matchOr_none {alts : List Pat} {v : Val} (h : ∀ p ∈ alts, matchPat M p v [] = none) :
    matchOr M alts v = none := by
  induction alts with
  | nil => rfl
  | cons p ps ih =>
    simp only [matchOr, h p (by simp)]
    exact ih (fun q hq => h q (by simp [hq]))

/-- `Refutes` の健全性。 -/
theorem refutes_sound {p : Pat} {t : Ty} (hr : Refutes p t) :
    ∀ {v : Val}, ValTy Sig v t → ∀ bs, matchPat M p v bs = none := by
  induction hr with
  | lit hf =>
    intro v hv bs
    simp [matchPat, litFits_sound _ _ hf hv]
  | objKind ht => intro v hv bs; exact matchPat_obj_nonobj (not_obj_of_notObjUnion ht hv)
  | @objField fs tfs k p tk hmem hget _ ih =>
    intro v hv bs
    obtain ⟨o, rfl, hk, hf⟩ := canon' hv
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hk k tk hget)
    simp only [matchPat]
    exact matchObj_none hmem hw (ih (hf k tk w hget hw)) bs
  | arrKind ht => intro v hv bs; exact matchPat_arr_nonarr (not_arr_of_notArrUnion ht hv)
  | @arrElem ps t p hmem _ ih =>
    intro v hv bs
    obtain ⟨xs, rfl, hxs⟩ := canon' hv
    simp only [matchPat]
    split
    · rename_i hl; exact matchArr_none hmem (beq_iff_eq.mp hl) hxs (fun w hw => ih hw) bs
    · rfl
  | or _ ih =>
    intro v hv bs
    simp [matchPat, matchOr_none (fun q hq => ih q hq hv [])]
  | union _ ih =>
    intro v hv bs
    obtain ⟨m, hm, hvm⟩ := canon' hv
    exact ih m hm hvm bs

theorem matchOr_some {alts : List Pat} {v : Val} {bs : Env} (h : matchOr M alts v = some bs) :
    ∃ p ∈ alts, matchPat M p v [] = some bs := by
  induction alts with
  | nil => simp [matchOr] at h
  | cons p ps ih =>
    simp only [matchOr] at h
    split at h
    · rename_i bs' hbs; cases h; exact ⟨p, by simp, hbs⟩
    · obtain ⟨q, hq, h'⟩ := ih h; exact ⟨q, by simp [hq], h'⟩

theorem envTy_nil_inv {Sig : TyEnv} {bs : Env} (h : EnvTy Sig bs []) : bs = [] := by
  cases h; rfl

mutual
/-- `PatTy` の健全性。 -/
theorem patTy_sound : ∀ {p : Pat} {t : Ty} {Δ Δ' : TyEnv}, PatTy p t Δ Δ' →
    ∀ {v : Val} {bs bs' : Env}, ValTy Sig v t → EnvTy Sig bs Δ → matchPat M p v bs = some bs' →
    EnvTy Sig bs' Δ'
  | _, _, _, _, .wild, _, _, _, _, hbs, hm => by simp [matchPat] at hm; subst hm; exact hbs
  | _, _, _, _, .var, _, _, _, hv, hbs, hm => by simp [matchPat] at hm; subst hm; exact .cons hv hbs
  | _, _, _, _, .lit, _, _, _, _, hbs, hm => by
    simp only [matchPat] at hm; split at hm <;> simp_all
  | _, _, _, _, .or halts, v, bs, bs', hv, hbs, hm => by
    simp only [matchPat, Option.map_eq_some_iff] at hm
    obtain ⟨b0, hmo, rfl⟩ := hm
    obtain ⟨q, hq, hq'⟩ := matchOr_some hmo
    have := envTy_nil_inv (patTy_sound (halts q hq) hv .nil hq')
    subst this
    simpa using hbs
  | _, _, _, _, .obj hobj, v, bs, bs', hv, hbs, hm => by
    obtain ⟨o, rfl, hk, hf⟩ := canon' hv
    simp only [matchPat] at hm
    exact patTyObj_sound hobj hk hf hbs hm
  | _, _, _, _, .arr harr, v, bs, bs', hv, hbs, hm => by
    obtain ⟨xs, rfl, hxs⟩ := canon' hv
    simp only [matchPat] at hm
    split at hm
    · rename_i hl; exact patTyArr_sound harr (beq_iff_eq.mp hl) hxs hbs hm
    · cases hm
  | p, _, _, _, .union hall, v, bs, bs', hv, hbs, hm => by
    obtain ⟨m, hmem, hvm⟩ := canon' hv
    have hnr : ¬ Refutes p m := fun hr => by
      rw [refutes_sound hr hvm bs] at hm; cases hm
    exact patTy_sound (hall m hmem hnr) hvm hbs hm

theorem patTyObj_sound : ∀ {fs : List (String × Pat)} {tfs : List (String × Ty)} {Δ Δ' : TyEnv},
    PatTyObj fs tfs Δ Δ' → ∀ {o : List (String × Val)} {bs bs' : Env},
    (∀ k t, assocGet tfs k = some t → (assocGet o k).isSome) →
    (∀ k t w, assocGet tfs k = some t → assocGet o k = some w → ValTy Sig w t) →
    EnvTy Sig bs Δ → matchObj M fs o bs = some bs' → EnvTy Sig bs' Δ'
  | _, _, _, _, .nil, _, _, _, _, _, hbs, hm => by simp [matchObj] at hm; subst hm; exact hbs
  | _, _, _, _, .cons (k := k) (tk := tk) hget hp hrest, o, bs, bs', hk, hf, hbs, hm => by
    simp only [matchObj] at hm
    split at hm
    · rename_i w hw
      simp only [Option.bind_eq_some_iff] at hm
      obtain ⟨b1, hb1, hm⟩ := hm
      exact patTyObj_sound hrest hk hf (patTy_sound hp (hf k tk w hget hw) hbs hb1) hm
    · cases hm

theorem patTyArr_sound : ∀ {ps : List Pat} {t : Ty} {Δ Δ' : TyEnv},
    PatTyArr ps t Δ Δ' → ∀ {xs : List Val} {bs bs' : Env},
    ps.length = xs.length → (∀ x ∈ xs, ValTy Sig x t) →
    EnvTy Sig bs Δ → matchArr M ps xs bs = some bs' → EnvTy Sig bs' Δ'
  | _, _, _, _, .nil, xs, _, _, hlen, _, hbs, hm => by
    cases xs with
    | nil => simp [matchArr] at hm; subst hm; exact hbs
    | cons _ _ => simp at hlen
  | _, _, _, _, .cons hp hrest, xs, bs, bs', hlen, hxs, hbs, hm => by
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [matchArr, Option.bind_eq_some_iff] at hm
      obtain ⟨b1, hb1, hm⟩ := hm
      exact patTyArr_sound hrest (by simpa using hlen) (fun y hy => hxs y (by simp [hy]))
        (patTy_sound hp (hxs x (by simp)) hbs hb1) hm
end

theorem findArm_spec {arms : List (Pat × Expr)} {v : Val} {body : Expr} {bs : Env}
    (h : findArm M arms v = some (body, bs)) : ∃ p, (p, body) ∈ arms ∧ matchPat M p v [] = some bs := by
  induction arms with
  | nil => simp [findArm] at h
  | cons a rest ih =>
    obtain ⟨p, b⟩ := a
    simp only [findArm] at h
    split at h
    · rename_i bs' hbs; cases h; exact ⟨p, by simp, hbs⟩
    · obtain ⟨q, hq, h'⟩ := ih h; exact ⟨q, by simp [hq], h'⟩

theorem findArm_exists {arms : List (Pat × Expr)} {v : Val}
    (h : ∃ p ∈ arms.map Prod.fst, (matchPat M p v []).isSome) : ∃ r, findArm M arms v = some r := by
  induction arms with
  | nil => simp at h
  | cons a rest ih =>
    obtain ⟨p, b⟩ := a
    simp only [findArm]
    split
    · exact ⟨_, rfl⟩
    · rename_i hnone
      apply ih
      obtain ⟨q, hq, hs⟩ := h
      simp at hq
      rcases hq with rfl | ⟨b', hq⟩
      · simp [hnone] at hs
      · exact ⟨q, by simp; exact ⟨b', hq⟩, hs⟩

/-- 網羅性があれば、型の付いた値でどれかのアームが選ばれる。 -/
theorem exhaustive_findArm {S : Ty} {arms : List (Pat × Expr)} {v : Val}
    (hex : Exhaustive S (arms.map Prod.fst)) (hv : ValTy Sig v S) : ∃ r, findArm M arms v = some r :=
  findArm_exists (hex M v (toShape hv))

end UmeLisp
