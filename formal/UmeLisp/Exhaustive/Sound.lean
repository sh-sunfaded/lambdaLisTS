import UmeLisp.Exhaustive.Matrix
import UmeLisp.Safety.Pattern
/-!
# 網羅性検査の健全性（ステージ3）

主定理 `checkExhaustive_sound`: 検査が網羅と答えれば、意味的な網羅性 `Exhaustive` が成り立つ。
ステージ2の `type_safety` は `Exhaustive` を前提に置いているので、この定理でその前提を検査の結果から得られる。
-/
namespace UmeLisp

variable {M : Model}

/-! ## 値の形の標準形 -/

/-- 型 U の形に応じた値の形（網羅性に要る型だけ。他は True）。 -/
def ShapeC (v : Val) : Ty → Prop
  | .bool => ∃ b, v = .bool b
  | .nil => v = .nil
  | .lit s => v = .str s
  | .obj tfs => ∃ fs, v = .obj fs ∧ (∀ k t, assocGet tfs k = some t → (assocGet fs k).isSome) ∧
      (∀ k t w, assocGet tfs k = some t → assocGet fs k = some w → VShape w t)
  | .union ms => ∃ m ∈ ms, VShape v m
  | _ => True

theorem shapeC : ∀ {v : Val} {T : Ty}, VShape v T → ∀ {U : Ty}, Sub T U → ShapeC v U
  | _, _, .sub h s, _, hU => shapeC h (s.trans hU)
  | _, _, (.num x), _, hU => by
    cases hU with
    | refl => trivial
    | unionR hm h => exact ⟨_, hm, .sub (.num x) h⟩
  | _, _, (.dec x), _, hU => by
    cases hU with
    | refl => trivial
    | unionR hm h => exact ⟨_, hm, .sub (.dec x) h⟩
  | _, _, (.str s), _, hU => by
    cases hU with
    | refl => rfl
    | litStr => trivial
    | unionR hm h => exact ⟨_, hm, .sub (.str s) h⟩
  | _, _, (.bool b), _, hU => by
    cases hU with
    | refl => exact ⟨b, rfl⟩
    | unionR hm h => exact ⟨_, hm, .sub (.bool b) h⟩
  | _, _, .nil, _, hU => by
    cases hU with
    | refl => rfl
    | unionR hm h => exact ⟨_, hm, .sub .nil h⟩
  | _, _, (.arr hxs), _, hU => by
    cases hU with
    | refl => trivial
    | arr _ => trivial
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
    | refl => trivial
    | res _ _ => trivial
    | unionR hm h' => exact ⟨_, hm, .sub (.ok h) h'⟩
  | _, _, (.err h), _, hU => by
    cases hU with
    | refl => trivial
    | res _ _ => trivial
    | unionR hm h' => exact ⟨_, hm, .sub (.err h) h'⟩
  | _, _, .clo, _, hU => by
    cases hU with
    | refl => trivial
    | fn _ _ _ => trivial
    | unionR hm h => exact ⟨_, hm, .sub .clo h⟩
  | _, _, .prim, _, hU => by
    cases hU with
    | refl => trivial
    | fn _ _ _ => trivial
    | unionR hm h => exact ⟨_, hm, .sub .prim h⟩
  | _, _, .hostFn, _, hU => by
    cases hU with
    | refl => trivial
    | fn _ _ _ => trivial
    | unionR hm h => exact ⟨_, hm, .sub .hostFn h⟩

theorem shapeC' {v : Val} {T : Ty} (h : VShape v T) : ShapeC v T := shapeC h (.refl T)

/-! ## union の平坦化 -/

theorem flatL_sub {m : Ty} : ∀ {ms : List Ty}, m ∈ ms → ∀ x, x ∈ flat m → x ∈ flatL ms
  | m' :: ms, hm, x, hx => by
    simp only [flatL, List.mem_append]
    cases hm with
    | head => exact .inl hx
    | tail _ h => exact .inr (flatL_sub h x hx)

theorem flat_shape : ∀ (n : Nat) {v : Val} {t : Ty}, t.size ≤ n → VShape v t → ∃ m ∈ flat t, VShape v m
  | 0, _, t, hn, _ => absurd hn (by have := Ty.size_pos t; omega)
  | n + 1, v, t, hn, hv => by
    cases t with
    | union ms =>
      obtain ⟨m, hm, hvm⟩ := shapeC' hv
      have hsz : m.size ≤ n := by
        have := Ty.size_mem hm; simp [Ty.size] at hn; omega
      obtain ⟨x, hx, hvx⟩ := flat_shape n hsz hvm
      exact ⟨x, flatL_sub hm x hx, hvx⟩
    | _ => exact ⟨_, by simp [flat], hv⟩

theorem flat_shape' {v : Val} {t : Ty} (hv : VShape v t) : ∃ m ∈ flat t, VShape v m :=
  flat_shape _ (Nat.le_refl _) hv

theorem ctorsL_mem : ∀ {ms : List Ty} {cs : List (Ctor × List Ty)}, ctorsL ms = some cs →
    ∀ m ∈ ms, ∃ a, memberCtors m = some a ∧ ∀ x ∈ a, x ∈ cs
  | [], _, _, m, hm => by cases hm
  | m' :: ms, cs, h, m, hm => by
    simp only [ctorsL] at h
    split at h
    · rename_i a b ha hb
      cases h
      cases hm with
      | head => exact ⟨a, ha, fun x hx => List.mem_append_left _ hx⟩
      | tail _ hm' =>
        obtain ⟨a', ha', hsub⟩ := ctorsL_mem hb m hm'
        exact ⟨a', ha', fun x hx => List.mem_append_right _ (hsub x hx)⟩
    · cases h

/-! ## 値の分解 -/

/-- obj の値から、キー列の各値を取り出す。 -/
def getAll (fs : List (String × Val)) : List String → Option (List Val)
  | [] => some []
  | k :: ks =>
    match assocGet fs k, getAll fs ks with
    | some w, some ws => some (w :: ws)
    | _, _ => none

/-- コンストラクタ c で値を分解した引数。 -/
def decomp : Ctor → Val → Option (List Val)
  | .bool b, .bool b' => if b = b' then some [] else none
  | .nil, .nil => some []
  | .str s, .str s' => if s = s' then some [] else none
  | .obj ks, .obj fs => getAll fs ks
  | _, _ => none

def VShapes : List Val → List Ty → Prop
  | [], [] => True
  | v :: vs, t :: ts => VShape v t ∧ VShapes vs ts
  | _, _ => False

theorem vshapes_append : ∀ {ws : List Val} {as : List Ty} {vs : List Val} {ts : List Ty},
    VShapes ws as → VShapes vs ts → VShapes (ws ++ vs) (as ++ ts)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨h1, h2⟩, h => ⟨h1, vshapes_append h2 h⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem getAll_length {fs : List (String × Val)} : ∀ {ks : List String} {ws : List Val},
    getAll fs ks = some ws → ws.length = ks.length
  | [], ws, h => by simp [getAll] at h; subst h; rfl
  | k :: ks, ws, h => by
    simp only [getAll] at h
    split at h
    · rename_i w ws' _ hws; cases h; simp [getAll_length hws]
    · cases h

theorem decomp_length : ∀ {c : Ctor} {v : Val} {ws : List Val}, decomp c v = some ws → ws.length = c.arity
  | .bool b, .bool b', ws, h => by simp [decomp] at h; obtain ⟨_, rfl⟩ := h; rfl
  | .nil, .nil, ws, h => by simp [decomp] at h; subst h; rfl
  | .str s, .str s', ws, h => by simp [decomp] at h; obtain ⟨_, rfl⟩ := h; rfl
  | .obj ks, .obj fs, ws, h => by simp only [decomp] at h; simp [Ctor.arity, getAll_length h]
  | .bool _, .num _, _, h | .bool _, .dec _, _, h | .bool _, .str _, _, h | .bool _, .nil, _, h
  | .bool _, .arr _, _, h | .bool _, .obj _, _, h | .bool _, .ok _, _, h | .bool _, .err _, _, h
  | .bool _, .clo .., _, h | .bool _, .prim _, _, h | .bool _, .hostFn .., _, h => by simp [decomp] at h
  | .nil, .num _, _, h | .nil, .dec _, _, h | .nil, .str _, _, h | .nil, .bool _, _, h
  | .nil, .arr _, _, h | .nil, .obj _, _, h | .nil, .ok _, _, h | .nil, .err _, _, h
  | .nil, .clo .., _, h | .nil, .prim _, _, h | .nil, .hostFn .., _, h => by simp [decomp] at h
  | .str _, .num _, _, h | .str _, .dec _, _, h | .str _, .bool _, _, h | .str _, .nil, _, h
  | .str _, .arr _, _, h | .str _, .obj _, _, h | .str _, .ok _, _, h | .str _, .err _, _, h
  | .str _, .clo .., _, h | .str _, .prim _, _, h | .str _, .hostFn .., _, h => by simp [decomp] at h
  | .obj _, .num _, _, h | .obj _, .dec _, _, h | .obj _, .str _, _, h | .obj _, .bool _, _, h
  | .obj _, .nil, _, h | .obj _, .arr _, _, h | .obj _, .ok _, _, h | .obj _, .err _, _, h
  | .obj _, .clo .., _, h | .obj _, .prim _, _, h | .obj _, .hostFn .., _, h => by simp [decomp] at h

theorem assocGet_isSome_of_mem {α : Type} : ∀ {l : List (String × α)} {k : String},
    k ∈ l.map Prod.fst → (assocGet l k).isSome
  | (k', a) :: rest, k, h => by
    simp only [assocGet]
    split
    · rfl
    · simp only [List.map, List.mem_cons] at h
      cases h with
      | inl h => rename_i hne; exact absurd h.symm hne
      | inr h => exact assocGet_isSome_of_mem h

theorem getAll_shape {fs : List (String × Val)} {tfs : List (String × Ty)}
    (hk : ∀ k t, assocGet tfs k = some t → (assocGet fs k).isSome)
    (hf : ∀ k t w, assocGet tfs k = some t → assocGet fs k = some w → VShape w t) :
    ∀ (ks : List String), (∀ k ∈ ks, (assocGet tfs k).isSome) →
      ∃ ws, getAll fs ks = some ws ∧ VShapes ws (ks.map fun k => (assocGet tfs k).getD .nil)
  | [], _ => ⟨[], rfl, trivial⟩
  | k :: ks, hks => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hks k (by simp))
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hk k t ht)
    obtain ⟨ws, hws, hsh⟩ := getAll_shape hk hf ks (fun k' hk' => hks k' (by simp [hk']))
    refine ⟨w :: ws, by simp [getAll, hw, hws], ?_, hsh⟩
    simp only [ht, Option.getD_some]
    exact hf k t w ht hw

/-- 有限なメンバーの形を持つ値は、そのメンバーのどれかのコンストラクタで分解できる。 -/
theorem member_cover {v : Val} {m : Ty} {a : List (Ctor × List Ty)} (hv : VShape v m)
    (ha : memberCtors m = some a) : ∃ c args ws, (c, args) ∈ a ∧ decomp c v = some ws ∧ VShapes ws args := by
  cases m with
  | bool =>
    simp [memberCtors] at ha; subst ha
    obtain ⟨b, rfl⟩ := shapeC' hv
    cases b
    · exact ⟨.bool false, [], [], by simp, by simp [decomp], trivial⟩
    · exact ⟨.bool true, [], [], by simp, by simp [decomp], trivial⟩
  | nil =>
    simp [memberCtors] at ha; subst ha
    have h := shapeC' hv; simp only [ShapeC] at h; subst h
    exact ⟨.nil, [], [], by simp, by simp [decomp], trivial⟩
  | lit s =>
    simp [memberCtors] at ha; subst ha
    have h := shapeC' hv; simp only [ShapeC] at h; subst h
    exact ⟨.str s, [], [], by simp, by simp [decomp], trivial⟩
  | obj tfs =>
    simp [memberCtors] at ha; subst ha
    obtain ⟨fs, rfl, hk, hf⟩ := shapeC' hv
    obtain ⟨ws, hws, hsh⟩ := getAll_shape hk hf (tfs.map Prod.fst)
      (fun k hk' => assocGet_isSome_of_mem hk')
    exact ⟨.obj (tfs.map Prod.fst), objArgs tfs, ws, by simp, hws, hsh⟩
  | _ => simp [memberCtors] at ha

/-! ## 照合が環境によらないこと -/

mutual
theorem matchPat_env : ∀ (p : Pat) (v : Val) (bs bs' : Env),
    (matchPat M p v bs).isSome = (matchPat M p v bs').isSome
  | .wild, _, _, _ => rfl
  | .var _, _, _, _ => rfl
  | .lit l, v, bs, bs' => by simp only [matchPat]; split <;> rfl
  | .or alts, v, bs, bs' => by simp only [matchPat]; cases matchOr M alts v <;> rfl
  | .obj fs, v, bs, bs' => by
    cases v <;> simp only [matchPat]
    exact matchObj_env fs _ bs bs'
  | .arr ps, v, bs, bs' => by
    cases v <;> simp only [matchPat]
    split
    · exact matchArr_env ps _ bs bs'
    · rfl
theorem matchObj_env : ∀ (fs : List (String × Pat)) (o : List (String × Val)) (bs bs' : Env),
    (matchObj M fs o bs).isSome = (matchObj M fs o bs').isSome
  | [], _, _, _ => rfl
  | (k, p) :: rest, o, bs, bs' => by
    simp only [matchObj]
    cases assocGet o k with
    | none => rfl
    | some w =>
      simp only
      have h := matchPat_env p w bs bs'
      cases h1 : matchPat M p w bs <;> cases h2 : matchPat M p w bs' <;> simp_all
      exact matchObj_env rest o _ _
theorem matchArr_env : ∀ (ps : List Pat) (vs : List Val) (bs bs' : Env),
    (matchArr M ps vs bs).isSome = (matchArr M ps vs bs').isSome
  | [], _, _, _ => by simp [matchArr]
  | _ :: _, [], _, _ => by simp [matchArr]
  | p :: ps, v :: vs, bs, bs' => by
    simp only [matchArr]
    have h := matchPat_env p v bs bs'
    cases h1 : matchPat M p v bs <;> cases h2 : matchPat M p v bs' <;> simp_all
    exact matchArr_env ps vs _ _
end

/-- パターンが値に合う（束縛は問わない）。 -/
abbrev Matches (M : Model) (p : Pat) (v : Val) : Prop := (matchPat M p v []).isSome = true

theorem matchObj_of {o : List (String × Val)} : ∀ {flds : List (String × Pat)},
    (∀ kp ∈ flds, ∃ w, assocGet o kp.1 = some w ∧ Matches M kp.2 w) → ∀ bs, (matchObj M flds o bs).isSome = true
  | [], _, bs => by simp [matchObj]
  | (k, p) :: rest, h, bs => by
    obtain ⟨w, hw, hm⟩ := h (k, p) (by simp)
    simp only [matchObj, hw]
    have hm' : (matchPat M p w bs).isSome = true := by rw [matchPat_env p w bs []]; exact hm
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hm'
    simp only [he, Option.bind_some]
    exact matchObj_of (fun kp hkp => h kp (by simp [hkp])) e

theorem matchOr_of {v : Val} {a : Pat} : ∀ {alts : List Pat}, a ∈ alts → Matches M a v →
    (matchOr M alts v).isSome = true
  | b :: bs, hmem, hm => by
    simp only [matchOr]
    split
    · rfl
    · rename_i hnone
      cases hmem with
      | head => simp [Matches, hnone] at hm
      | tail _ h => exact matchOr_of h hm

/-! ## 行と行列 -/

def matchRow (M : Model) : List Pat → List Val → Bool
  | [], [] => true
  | p :: ps, v :: vs => (matchPat M p v []).isSome && matchRow M ps vs
  | _, _ => false

theorem matchRow_append : ∀ {a : List Pat} {ws : List Val} {b : List Pat} {vs : List Val},
    a.length = ws.length → matchRow M (a ++ b) (ws ++ vs) = true → matchRow M a ws = true ∧ matchRow M b vs = true
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, _ :: _, _, _, hl, h => by
    simp only [List.cons_append, matchRow, Bool.and_eq_true] at h ⊢
    have := matchRow_append (by simpa using hl) h.2
    exact ⟨⟨h.1, this.1⟩, this.2⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl

/-! ## or パターンの展開 -/

mutual
theorem expandHead_sound : ∀ (h : Pat) {q : Pat} {v : Val}, q ∈ expandHead h → Matches M q v → Matches M h v
  | .or alts, q, v, hq, hm => by
    simp only [expandHead] at hq
    obtain ⟨a, ha, hma⟩ := expandAlts_sound alts hq hm
    simp only [Matches, matchPat]
    have := matchOr_of ha hma (M := M)
    cases h' : matchOr M alts v with
    | none => simp [h'] at this
    | some _ => rfl
  | .wild, q, v, hq, hm => by simp [expandHead] at hq; subst hq; exact hm
  | .var _, q, v, hq, hm => by simp [expandHead] at hq; subst hq; exact hm
  | .lit _, q, v, hq, hm => by simp [expandHead] at hq; subst hq; exact hm
  | .obj _, q, v, hq, hm => by simp [expandHead] at hq; subst hq; exact hm
  | .arr _, q, v, hq, hm => by simp [expandHead] at hq; subst hq; exact hm
theorem expandAlts_sound : ∀ (alts : List Pat) {q : Pat} {v : Val}, q ∈ expandAlts alts → Matches M q v →
    ∃ a ∈ alts, Matches M a v
  | [], _, _, hq, _ => by simp [expandAlts] at hq
  | a :: as, q, v, hq, hm => by
    simp only [expandAlts, List.mem_append] at hq
    cases hq with
    | inl h => exact ⟨a, by simp, expandHead_sound a h hm⟩
    | inr h =>
      obtain ⟨b, hb, hmb⟩ := expandAlts_sound as h hm
      exact ⟨b, by simp [hb], hmb⟩
end

/-! ## 特殊化の健全性 -/

theorem spec_length : ∀ {c : Ctor} {q : Pat} {sub : List Pat}, spec c q = some sub → sub.length = c.arity
  | c, .wild, sub, h => by simp [spec] at h; subst h; simp
  | c, .var _, sub, h => by simp [spec] at h; subst h; simp
  | c, .lit l, sub, h => by
    cases c <;> cases l <;> simp [spec] at h <;> first | (obtain ⟨_, rfl⟩ := h; rfl) | (subst h; rfl)
  | c, .obj flds, sub, h => by
    cases c <;> simp [spec] at h
    obtain ⟨_, rfl⟩ := h; simp [Ctor.arity]
  | c, .arr _, sub, h => by cases c <;> simp [spec] at h
  | c, .or _, sub, h => by cases c <;> simp [spec] at h

theorem keysUnique_assoc {α : Type} : ∀ {l : List (String × α)} {k : String} {a : α},
    keysUnique (l.map Prod.fst) = true → (k, a) ∈ l → assocGet l k = some a
  | (k', a') :: rest, k, a, hu, hm => by
    simp only [List.map, keysUnique, Bool.and_eq_true, Bool.not_eq_true'] at hu
    simp only [assocGet]
    cases hm with
    | head => simp
    | tail _ hm' =>
      have hk : k ≠ k' := by
        intro he; subst he
        have : k ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(k, a), hm', rfl⟩
        simp [this] at hu
      simp [Ne.symm hk]
      exact keysUnique_assoc hu.2 hm'

theorem getAll_row {fs : List (String × Val)} {sp : String → Pat} : ∀ {ks : List String} {ws : List Val},
    getAll fs ks = some ws → matchRow M (ks.map sp) ws = true →
    ∀ k ∈ ks, ∃ w, assocGet fs k = some w ∧ Matches M (sp k) w
  | [], _, _, _, k, hk => by cases hk
  | k :: ks, ws, hg, hr, k', hk' => by
    simp only [getAll] at hg
    split at hg
    · rename_i w ws' hw hws
      cases hg
      simp only [List.map, matchRow, Bool.and_eq_true] at hr
      cases hk' with
      | head => exact ⟨w, hw, hr.1⟩
      | tail _ h => exact getAll_row hws hr.2 k' h
    · cases hg

/-- 特殊化で得た部分パターンが分解した引数に合えば、元のパターンが値に合う。 -/
theorem spec_sound : ∀ {c : Ctor} {q : Pat} {sub : List Pat} {v : Val} {ws : List Val},
    spec c q = some sub → decomp c v = some ws → matchRow M sub ws = true → Matches M q v
  | _, .wild, _, _, _, _, _, _ => by simp [Matches, matchPat]
  | _, .var _, _, _, _, _, _, _ => by simp [Matches, matchPat]
  | c, .lit l, sub, v, ws, hs, hd, _ => by
    cases c <;> cases l <;> simp [spec] at hs
    · obtain ⟨rfl, -⟩ := hs
      cases v <;> simp [decomp] at hd
      obtain ⟨rfl, -⟩ := hd
      simp [Matches, matchPat, Lit.toVal, valEq]
    · cases v <;> simp [decomp] at hd
      simp [Matches, matchPat, Lit.toVal, valEq]
    · obtain ⟨rfl, -⟩ := hs
      cases v <;> simp [decomp] at hd
      obtain ⟨rfl, -⟩ := hd
      simp [Matches, matchPat, Lit.toVal, valEq]
  | c, .obj flds, sub, v, ws, hs, hd, hr => by
    cases c with
    | obj ks =>
      simp only [spec] at hs
      split at hs
      · rename_i hcond
        cases hs
        simp only [Bool.and_eq_true, List.all_eq_true] at hcond
        cases v <;> simp [decomp] at hd
        rename_i fs
        have hrow := getAll_row hd hr
        simp only [Matches, matchPat]
        apply matchObj_of
        intro kp hkp
        have hk : kp.1 ∈ ks := by simpa using hcond.2 kp hkp
        obtain ⟨w, hw, hm⟩ := hrow kp.1 hk
        refine ⟨w, hw, ?_⟩
        have ha : assocGet flds kp.1 = some kp.2 := keysUnique_assoc hcond.1 hkp
        simpa [ha] using hm
      · cases hs
    | _ => simp [spec] at hs
  | c, .arr _, _, _, _, hs, _, _ => by cases c <;> simp [spec] at hs
  | c, .or _, _, _, _, hs, _, _ => by cases c <;> simp [spec] at hs

theorem mem_specialize {c : Ctor} {rows : List (List Pat)} {r' : List Pat} (h : r' ∈ specialize c rows) :
    ∃ hd rest, hd :: rest ∈ rows ∧ ∃ q ∈ expandHead hd, ∃ sub, spec c q = some sub ∧ r' = sub ++ rest := by
  simp only [specialize, List.mem_flatMap] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | nil => simp at h
  | cons hd rest =>
    simp only [List.mem_filterMap, Option.map_eq_some_iff] at h
    obtain ⟨q, hq, sub, hs, rfl⟩ := h
    exact ⟨hd, rest, hr, q, hq, sub, hs, rfl⟩

theorem mem_defaultM {rows : List (List Pat)} {r' : List Pat} (h : r' ∈ defaultM rows) :
    ∃ hd, hd :: r' ∈ rows ∧ ∃ q ∈ expandHead hd, q.isWild = true := by
  simp only [defaultM, List.mem_flatMap] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | nil => simp at h
  | cons hd rest =>
    simp only [List.mem_filterMap] at h
    obtain ⟨q, hq, hw⟩ := h
    split at hw
    · cases hw; rename_i hwild; exact ⟨hd, hr, q, hq, hwild⟩
    · cases hw

theorem wild_matches {q : Pat} {v : Val} (h : q.isWild = true) : Matches M q v := by
  cases q <;> simp [Pat.isWild] at h <;> simp [Matches, matchPat]

/-! ## 主定理 -/

theorem covered_sound : ∀ (n : Nat) (rows : List (List Pat)) (ts : List Ty), covered n rows ts = true →
    ∀ vs, VShapes vs ts → ∃ r ∈ rows, matchRow M r vs = true
  | 0, _, _, h, _, _ => by simp [covered] at h
  | n + 1, rows, [], h, vs, hvs => by
    cases vs with
    | cons _ _ => exact hvs.elim
    | nil =>
      simp only [covered, List.any_eq_true] at h
      obtain ⟨r, hr, he⟩ := h
      cases r with
      | nil => exact ⟨[], hr, rfl⟩
      | cons _ _ => simp at he
  | n + 1, rows, t :: ts, h, vs, hvs => by
    cases vs with
    | nil => exact hvs.elim
    | cons v vs =>
      obtain ⟨hv, hvs⟩ := hvs
      simp only [covered] at h
      split at h
      · rename_i cs hcs
        obtain ⟨m, hm, hvm⟩ := flat_shape' hv
        obtain ⟨a, ha, hsub⟩ := ctorsL_mem hcs m hm
        obtain ⟨c, args, ws, hca, hd, hws⟩ := member_cover hvm ha
        simp only [List.all_eq_true] at h
        have hc := h (c, args) (hsub _ hca)
        obtain ⟨r', hr', hm'⟩ := covered_sound n _ _ hc (ws ++ vs) (vshapes_append hws hvs)
        obtain ⟨hd', rest, hrow, q, hq, sub, hs, rfl⟩ := mem_specialize hr'
        have hlen : sub.length = ws.length := by rw [spec_length hs, decomp_length hd]
        obtain ⟨h1, h2⟩ := matchRow_append hlen hm'
        have hmq := spec_sound hs hd h1
        refine ⟨hd' :: rest, hrow, ?_⟩
        simp only [matchRow, Bool.and_eq_true]
        exact ⟨expandHead_sound hd' hq hmq, h2⟩
      · obtain ⟨r', hr', hm'⟩ := covered_sound n _ _ h vs hvs
        obtain ⟨hd', hrow, q, hq, hw⟩ := mem_defaultM hr'
        refine ⟨hd' :: r', hrow, ?_⟩
        simp only [matchRow, Bool.and_eq_true]
        exact ⟨expandHead_sound hd' hq (wild_matches hw), hm'⟩

/-- 任意の燃料で、行列検査が網羅と答えれば意味的に網羅している。 -/
theorem covered_exhaustive {n : Nat} {S : Ty} {ps : List Pat}
    (h : covered n (ps.map fun p => [p]) [S] = true) : Exhaustive S ps := by
  intro M v hv
  obtain ⟨r, hr, hm⟩ := covered_sound (M := M) n _ [S] h [v] ⟨hv, trivial⟩
  simp only [List.mem_map] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  simp only [matchRow, Bool.and_eq_true] at hm
  exact ⟨p, hp, hm.1⟩

/-- 網羅性検査の健全性（ステージ3の主定理）。 -/
theorem checkExhaustive_sound {S : Ty} {ps : List Pat} (h : checkExhaustive S ps = true) : Exhaustive S ps :=
  covered_exhaustive h

end UmeLisp
