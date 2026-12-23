import UmeLisp.Typing.Typing
import UmeLisp.Safety.SubTrans
/-!
# 値の標準形（ステージ2）

`ValTy v T` と `Sub T U` から、U の形に応じた v の形を取り出す。
-/
namespace UmeLisp

variable {Sig : TyEnv}

theorem primTy_fn {p : Prim} {t : Ty} (h : PrimTy p t) : ∃ ps r, t = .fn ps r := by
  cases h <;> exact ⟨_, _, rfl⟩

/-- 型 U の形に応じた値の形。 -/
def Canon (Sig : TyEnv) (v : Val) : Ty → Prop
  | .num => ∃ x, v = .num x
  | .dec => ∃ x, v = .dec x
  | .str => ∃ s, v = .str s
  | .lit s => v = .str s
  | .bool => ∃ b, v = .bool b
  | .nil => v = .nil
  | .arr t => ∃ xs, v = .arr xs ∧ ∀ x ∈ xs, ValTy Sig x t
  | .obj tfs => ∃ fs, v = .obj fs ∧ (∀ k t, assocGet tfs k = some t → (assocGet fs k).isSome) ∧
      (∀ k t w, assocGet tfs k = some t → assocGet fs k = some w → ValTy Sig w t)
  | .res o e => (∃ w, v = .ok w ∧ ValTy Sig w o) ∨ (∃ w, v = .err w ∧ ValTy Sig w e)
  | .fn qs r =>
      (∃ env Γ ps body name r', v = .clo env ps body name ∧ EnvTy Sig env Γ ∧
        Sub (.fn (ps.map Prod.snd) r') (.fn qs r) ∧ HasType Sig (paramEnv ps ++ Γ) body r') ∨
      (∃ p ps' r', v = .prim p ∧ PrimTy p (.fn ps' r') ∧ Sub (.fn ps' r') (.fn qs r)) ∨
      (∃ eff d, v = .hostFn eff d ∧ ValTy Sig d r)
  | .union ms => ∃ m ∈ ms, ValTy Sig v m

theorem canon : ∀ {v : Val} {T : Ty}, ValTy Sig v T → ∀ {U : Ty}, Sub T U → Canon Sig v U
  | _, _, .sub h s, _, hU => canon h (s.trans hU)
  | _, _, (.num x), _, hU => by
    cases hU with
    | refl => exact ⟨x, rfl⟩
    | unionR hm h => exact ⟨_, hm, .sub (.num x) h⟩
  | _, _, (.dec x), _, hU => by
    cases hU with
    | refl => exact ⟨x, rfl⟩
    | unionR hm h => exact ⟨_, hm, .sub (.dec x) h⟩
  | _, _, (.str s), _, hU => by
    cases hU with
    | refl => rfl
    | litStr => exact ⟨s, rfl⟩
    | unionR hm h => exact ⟨_, hm, .sub (.str s) h⟩
  | _, _, (.bool b), _, hU => by
    cases hU with
    | refl => exact ⟨b, rfl⟩
    | unionR hm h => exact ⟨_, hm, .sub (.bool b) h⟩
  | _, _, .nil, _, hU => by
    cases hU with
    | refl => rfl
    | unionR hm h => exact ⟨_, hm, .sub (.nil) h⟩
  | _, _, (.arr hxs), _, hU => by
    cases hU with
    | refl => exact ⟨_, rfl, hxs⟩
    | arr h => exact ⟨_, rfl, fun x hx => .sub (hxs x hx) h⟩
    | unionR hm h => exact ⟨_, hm, .sub (.arr hxs) h⟩
  | _, _, (.obj hk hf), _, hU => by
    cases hU with
    | refl => exact ⟨_, rfl, hk, hf⟩
    | obj hk' hs' =>
      refine ⟨_, rfl, fun k t ht => ?_, fun k t w ht hw => ?_⟩
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hk' k t ht)
        exact hk k u hu
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hk' k t ht)
        exact .sub (hf k u w hu hw) (hs' k u t ht hu)
    | unionR hm h => exact ⟨_, hm, .sub (.obj hk hf) h⟩
  | _, _, (.ok h), _, hU => by
    cases hU with
    | refl => exact .inl ⟨_, rfl, h⟩
    | res ho _ => exact .inl ⟨_, rfl, .sub h ho⟩
    | unionR hm h' => exact ⟨_, hm, .sub (.ok h) h'⟩
  | _, _, (.err h), _, hU => by
    cases hU with
    | refl => exact .inr ⟨_, rfl, h⟩
    | res _ he => exact .inr ⟨_, rfl, .sub h he⟩
    | unionR hm h' => exact ⟨_, hm, .sub (.err h) h'⟩
  | _, _, (.clo henv hb), _, hU => by
    cases hU with
    | refl => exact .inl ⟨_, _, _, _, _, _, rfl, henv, .refl _, hb⟩
    | fn hlen hps hr => exact .inl ⟨_, _, _, _, _, _, rfl, henv, .fn hlen hps hr, hb⟩
    | unionR hm h => exact ⟨_, hm, .sub (.clo henv hb) h⟩
  | _, _, (.prim hp), _, hU => by
    obtain ⟨ps, r, rfl⟩ := primTy_fn hp
    cases hU with
    | refl => exact .inr (.inl ⟨_, _, _, rfl, hp, .refl _⟩)
    | fn hlen hps hr => exact .inr (.inl ⟨_, _, _, rfl, hp, .fn hlen hps hr⟩)
    | unionR hm h => exact ⟨_, hm, .sub (.prim hp) h⟩
  | _, _, (.hostFn hd), _, hU => by
    cases hU with
    | refl => exact .inr (.inr ⟨_, _, rfl, hd⟩)
    | fn _ _ hr => exact .inr (.inr ⟨_, _, rfl, .sub hd hr⟩)
    | unionR hm h => exact ⟨_, hm, .sub (.hostFn hd) h⟩

theorem canon' {v : Val} {T : Ty} (h : ValTy Sig v T) : Canon Sig v T := canon h (.refl T)

end UmeLisp
