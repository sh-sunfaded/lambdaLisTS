import UmeLisp.Typing.Subtype
/-!
# 部分型の推移律（ステージ2）

中央の型の大きさについての帰納法と、両側の導出についての帰納法で示す。
-/
namespace UmeLisp

mutual
def Ty.size : Ty → Nat
  | .num | .dec | .str | .bool | .nil | .lit _ => 1
  | .arr t => t.size + 1
  | .union ms => Ty.sizeList ms + 1
  | .obj fs => Ty.sizeFields fs + 1
  | .res o e => o.size + e.size + 1
  | .fn ps r => Ty.sizeList ps + r.size + 1

def Ty.sizeList : List Ty → Nat
  | [] => 0
  | t :: ts => t.size + Ty.sizeList ts

def Ty.sizeFields : List (String × Ty) → Nat
  | [] => 0
  | (_, t) :: fs => t.size + Ty.sizeFields fs
end

theorem Ty.size_pos (t : Ty) : 0 < t.size := by
  cases t <;> simp [Ty.size] <;> omega

theorem Ty.size_mem {t : Ty} : ∀ {ms : List Ty}, t ∈ ms → t.size ≤ Ty.sizeList ms
  | m :: ms, h => by
    simp [Ty.sizeList]
    cases h with
    | head => omega
    | tail _ h' => have := Ty.size_mem h'; omega

theorem Ty.size_getElem {ms : List Ty} {i : Nat} (h : i < ms.length) : ms[i].size ≤ Ty.sizeList ms :=
  Ty.size_mem (List.getElem_mem h)

theorem Ty.size_assoc : ∀ {fs : List (String × Ty)} {k : String} {t : Ty},
    assocGet fs k = some t → t.size ≤ Ty.sizeFields fs
  | (k', t') :: fs, k, t, h => by
    simp [assocGet] at h
    simp [Ty.sizeFields]
    split at h
    · cases h; omega
    · have := Ty.size_assoc h; omega

/-- 中央が `str` のとき。 -/
theorem sub_trans_aux : ∀ (n : Nat) (b : Ty), b.size ≤ n → ∀ {a c : Ty}, Sub a b → Sub b c → Sub a c := by
  intro n
  induction n with
  | zero => intro b hb; have := Ty.size_pos b; omega
  | succ n IH =>
    intro b hb a c h1 h2
    induction h1 generalizing c with
    | refl => exact h2
    | litStr s =>
      generalize hx : Ty.str = x at h2
      induction h2 with
      | refl => subst hx; exact .litStr s
      | unionR hm _ ih2 => exact .unionR hm (ih2 hx)
      | litStr | arr | res | fn | obj | unionL => cases hx
    | @arr a' b' h ih1 =>
      generalize hx : Ty.arr b' = x at h2
      induction h2 with
      | refl => subst hx; exact .arr h
      | @arr x' c' h' =>
        cases hx
        have : b'.size ≤ n := by simp [Ty.size] at hb; omega
        exact .arr (IH b' this h h')
      | unionR hm _ ih2 => exact .unionR hm (ih2 hx)
      | litStr | res | fn | obj | unionL => cases hx
    | @res o₁ e₁ o₂ e₂ ho he _ _ =>
      generalize hx : Ty.res o₂ e₂ = x at h2
      induction h2 with
      | refl => subst hx; exact .res ho he
      | @res _ _ o₃ e₃ ho' he' =>
        cases hx
        have h₁ : o₂.size ≤ n := by simp [Ty.size] at hb; omega
        have h₂ : e₂.size ≤ n := by simp [Ty.size] at hb; omega
        exact .res (IH o₂ h₁ ho ho') (IH e₂ h₂ he he')
      | unionR hm _ ih2 => exact .unionR hm (ih2 hx)
      | litStr | arr | fn | obj | unionL => cases hx
    | @fn ps qs r₁ r₂ hlen hps hr _ _ =>
      generalize hx : Ty.fn qs r₂ = x at h2
      induction h2 with
      | refl => subst hx; exact .fn hlen hps hr
      | @fn qs' us r₂' r₃ hlen' hps' hr' =>
        cases hx
        refine .fn (hlen.trans hlen') (fun i h₁ h₃ => ?_) ?_
        · have h₂ : i < qs.length := hlen ▸ h₁
          have hs : qs[i].size ≤ n := by
            have := Ty.size_getElem h₂; simp [Ty.size] at hb; omega
          exact IH _ hs (hps' i h₂ h₃) (hps i h₁ h₂)
        · have hs : r₂.size ≤ n := by simp [Ty.size] at hb; omega
          exact IH r₂ hs hr hr'
      | unionR hm _ ih2 => exact .unionR hm (ih2 hx)
      | litStr | arr | res | obj | unionL => cases hx
    | @obj fs gs hk hs _ =>
      generalize hx : Ty.obj gs = x at h2
      induction h2 with
      | refl => subst hx; exact .obj hk hs
      | @obj gs' us hk' hs' =>
        cases hx
        refine .obj (fun k t ht => ?_) (fun k s t ht hf => ?_)
        · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hk' k t ht)
          exact hk k u hu
        · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hk' k t ht)
          have hsz : u.size ≤ n := by
            have := Ty.size_assoc hu; simp [Ty.size] at hb; omega
          exact IH u hsz (hs k s u hu hf) (hs' k u t ht hu)
      | unionR hm _ ih2 => exact .unionR hm (ih2 hx)
      | litStr | arr | res | fn | unionL => cases hx
    | @unionR s t ms hm h ih1 =>
      generalize hx : Ty.union ms = x at h2
      induction h2 with
      | refl => subst hx; exact .unionR hm h
      | unionR hm' _ ih2 => exact .unionR hm' (ih2 hx)
      | @unionL c' ms' hall =>
        cases hx
        have ht : t.size ≤ n := by
          have := Ty.size_mem hm; simp [Ty.size] at hb; omega
        exact IH t ht h (hall t hm)
      | litStr | arr | res | fn | obj => cases hx
    | unionL _ ih1 => exact .unionL (fun m hm => ih1 m hm hb h2)

theorem Sub.trans {a b c : Ty} (h1 : Sub a b) (h2 : Sub b c) : Sub a c :=
  sub_trans_aux b.size b (Nat.le_refl _) h1 h2

end UmeLisp
