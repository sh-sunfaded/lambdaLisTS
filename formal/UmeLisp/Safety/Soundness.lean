import UmeLisp.Safety.Basic
/-!
# 型安全性（ステージ2の主定理）

純粋な部分のプログラム（`ProgTy P`）と型の付いた式について、燃料つき評価の結果は
「型の誤り（wrong）ではなく、値ならその型を持つ」。どの `Model`、どの燃料、どの評価状態でも成り立つ。

評価器の相互再帰する関数それぞれについての主張を `Good n` にまとめ、燃料 n についての帰納法で示す。
-/
namespace UmeLisp

section
variable (M : Model) (P : Prog)

/-- find / any? / all? の結果の型。 -/
def searchTy : Search → Ty → Ty
  | .find, a => Ty.option a
  | .any, _ => .bool
  | .all, _ => .bool

structure Good (n : Nat) : Prop where
  eval : ∀ (env : Env) (Γ : TyEnv) (st : St) (entered : Bool) (e : Expr) (T : Ty),
    EnvTy (PSig P) env Γ → HasType (PSig P) Γ e T →
    SafeR (fun v => ValTy (PSig P) v T) (eval M P n env st entered e).1
  evalList : ∀ (env : Env) (Γ : TyEnv) (st : St) (es : List Expr) (ts : List Ty),
    EnvTy (PSig P) env Γ → HasTypeList (PSig P) Γ es ts →
    SafeR (fun vs => ValsTy (PSig P) vs ts) (evalList M P n env st es).1
  evalDo : ∀ (env vars : Env) (Γ : TyEnv) (st : St) (binds : List (Option String × Expr))
    (e : Ty) (Γ' : TyEnv),
    EnvTy (PSig P) (vars ++ env) Γ → HasTypeDo (PSig P) Γ binds e Γ' →
    SafeR (fun r => match r with
      | .inl v => ∀ t, ValTy (PSig P) v (.res t e)
      | .inr vars' => EnvTy (PSig P) (vars' ++ env) Γ') (evalDo M P n env vars st binds).1
  apply : ∀ (f : Val) (args : List Val) (qs : List Ty) (r : Ty) (st : St),
    ValTy (PSig P) f (.fn qs r) → ValsTy (PSig P) args qs →
    SafeR (fun v => ValTy (PSig P) v r) (apply M P n f args st).1
  applyPrim : ∀ (p : Prim) (args : List Val) (ps : List Ty) (r : Ty) (st : St),
    PrimTy p (.fn ps r) → ValsTy (PSig P) args ps →
    SafeR (fun v => ValTy (PSig P) v r) (applyPrim M P n p args st).1
  mapVals : ∀ (f : Val) (xs : List Val) (a b : Ty) (st : St),
    ValTy (PSig P) f (.fn [a] b) → (∀ x ∈ xs, ValTy (PSig P) x a) →
    SafeR (fun rs => ∀ y ∈ rs, ValTy (PSig P) y b) (mapVals M P n f xs st).1
  filterVals : ∀ (f : Val) (xs : List Val) (a : Ty) (st : St),
    ValTy (PSig P) f (.fn [a] .bool) → (∀ x ∈ xs, ValTy (PSig P) x a) →
    SafeR (fun rs => ∀ y ∈ rs, ValTy (PSig P) y a) (filterVals M P n f xs st).1
  foldVals : ∀ (f acc : Val) (xs : List Val) (a b : Ty) (st : St),
    ValTy (PSig P) f (.fn [b, a] b) → ValTy (PSig P) acc b → (∀ x ∈ xs, ValTy (PSig P) x a) →
    SafeR (fun v => ValTy (PSig P) v b) (foldVals M P n f acc xs st).1
  searchVals : ∀ (k : Search) (f : Val) (xs : List Val) (a : Ty) (st : St),
    ValTy (PSig P) f (.fn [a] .bool) → (∀ x ∈ xs, ValTy (PSig P) x a) →
    SafeR (fun v => ValTy (PSig P) v (searchTy k a)) (searchVals M P n k f xs st).1
  traverseVals : ∀ (f : Val) (xs acc : List Val) (a b e : Ty) (st : St),
    ValTy (PSig P) f (.fn [a] (.res b e)) → (∀ x ∈ xs, ValTy (PSig P) x a) →
    (∀ y ∈ acc, ValTy (PSig P) y b) →
    SafeR (fun v => ValTy (PSig P) v (.res (.arr b) e)) (traverseVals M P n f xs acc st).1

theorem good_zero : Good M P 0 where
  eval := by intros; simp [UmeLisp.eval, SafeR]
  evalList := by intros; simp [UmeLisp.evalList, SafeR]
  evalDo := by intros; simp [UmeLisp.evalDo, SafeR]
  apply := by intros; simp [UmeLisp.apply, SafeR]
  applyPrim := by intros; simp [UmeLisp.applyPrim, SafeR]
  mapVals := by intros; simp [UmeLisp.mapVals, SafeR]
  filterVals := by intros; simp [UmeLisp.filterVals, SafeR]
  foldVals := by intros; simp [UmeLisp.foldVals, SafeR]
  searchVals := by intros; simp [UmeLisp.searchVals, SafeR]
  traverseVals := by intros; simp [UmeLisp.traverseVals, SafeR]

end

section
variable {M : Model} {P : Prog} {n : Nat}

theorem step_mapVals (ih : Good M P n) (f : Val) (xs : List Val) (a b : Ty) (st : St)
    (hf : ValTy (PSig P) f (.fn [a] b)) (hxs : ∀ x ∈ xs, ValTy (PSig P) x a) :
    SafeR (fun rs => ∀ y ∈ rs, ValTy (PSig P) y b) (mapVals M P (n + 1) f xs st).1 := by
  cases xs with
  | nil => simp [mapVals, SafeR]
  | cons x xs =>
    simp only [mapVals]
    have h1 := ih.apply f [x] [a] b st hf (.cons (hxs x (by simp)) .nil)
    generalize apply M P n f [x] st = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok r =>
      dsimp only
      have h2 := ih.mapVals f xs a b s1 hf (fun y hy => hxs y (by simp [hy]))
      generalize mapVals M P n f xs s1 = B at h2 ⊢
      obtain ⟨r2, s2⟩ := B
      cases r2 with
      | error h => exact SafeR.err h2
      | ok rs =>
        intro y hy
        simp at hy
        rcases hy with rfl | hy
        · exact h1
        · exact h2 y hy

theorem step_filterVals (ih : Good M P n) (f : Val) (xs : List Val) (a : Ty) (st : St)
    (hf : ValTy (PSig P) f (.fn [a] .bool)) (hxs : ∀ x ∈ xs, ValTy (PSig P) x a) :
    SafeR (fun rs => ∀ y ∈ rs, ValTy (PSig P) y a) (filterVals M P (n + 1) f xs st).1 := by
  cases xs with
  | nil => simp [filterVals, SafeR]
  | cons x xs =>
    simp only [filterVals]
    have h1 := ih.apply f [x] [a] .bool st hf (.cons (hxs x (by simp)) .nil)
    generalize apply M P n f [x] st = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok r =>
      obtain ⟨b, rfl⟩ := canon' h1
      dsimp only
      have h2 := ih.filterVals f xs a s1 hf (fun y hy => hxs y (by simp [hy]))
      generalize filterVals M P n f xs s1 = B at h2 ⊢
      obtain ⟨r2, s2⟩ := B
      cases r2 with
      | error h => exact SafeR.err h2
      | ok rs =>
        intro y hy
        cases b <;> simp at hy
        · exact h2 y hy
        · rcases hy with rfl | hy
          · exact hxs y (by simp)
          · exact h2 y hy

theorem step_foldVals (ih : Good M P n) (f acc : Val) (xs : List Val) (a b : Ty) (st : St)
    (hf : ValTy (PSig P) f (.fn [b, a] b)) (hacc : ValTy (PSig P) acc b)
    (hxs : ∀ x ∈ xs, ValTy (PSig P) x a) :
    SafeR (fun v => ValTy (PSig P) v b) (foldVals M P (n + 1) f acc xs st).1 := by
  cases xs with
  | nil => simp [foldVals, SafeR]; exact hacc
  | cons x xs =>
    simp only [foldVals]
    have h1 := ih.apply f [acc, x] [b, a] b st hf (.cons hacc (.cons (hxs x (by simp)) .nil))
    generalize apply M P n f [acc, x] st = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok v =>
      dsimp only
      exact ih.foldVals f v xs a b s1 hf h1 (fun y hy => hxs y (by simp [hy]))

theorem step_searchVals (ih : Good M P n) (k : Search) (f : Val) (xs : List Val) (a : Ty) (st : St)
    (hf : ValTy (PSig P) f (.fn [a] .bool)) (hxs : ∀ x ∈ xs, ValTy (PSig P) x a) :
    SafeR (fun v => ValTy (PSig P) v (searchTy k a)) (searchVals M P (n + 1) k f xs st).1 := by
  cases xs with
  | nil =>
    cases k <;> simp [searchVals, SafeR, searchTy]
    · exact .sub .nil (.unionR (by simp) (.refl _))
    · exact .bool _
    · exact .bool _
  | cons x xs =>
    simp only [searchVals]
    have h1 := ih.apply f [x] [a] .bool st hf (.cons (hxs x (by simp)) .nil)
    generalize apply M P n f [x] st = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok r =>
      obtain ⟨b, rfl⟩ := canon' h1
      have hrest := ih.searchVals k f xs a s1 hf (fun y hy => hxs y (by simp [hy]))
      cases k <;> cases b <;> simp only [searchTy] at hrest ⊢ <;> first
        | exact hrest
        | exact SafeR.ok (.bool _)
        | exact SafeR.ok (.sub (hxs x (by simp)) (.unionR (by simp) (.refl _)))

theorem step_traverseVals (ih : Good M P n) (f : Val) (xs acc : List Val) (a b e : Ty) (st : St)
    (hf : ValTy (PSig P) f (.fn [a] (.res b e))) (hxs : ∀ x ∈ xs, ValTy (PSig P) x a)
    (hacc : ∀ y ∈ acc, ValTy (PSig P) y b) :
    SafeR (fun v => ValTy (PSig P) v (.res (.arr b) e)) (traverseVals M P (n + 1) f xs acc st).1 := by
  cases xs with
  | nil =>
    simp [traverseVals, SafeR]
    exact .ok (.arr (fun y hy => hacc y (by simpa using hy)))
  | cons x xs =>
    simp only [traverseVals]
    have h1 := ih.apply f [x] [a] (.res b e) st hf (.cons (hxs x (by simp)) .nil)
    generalize apply M P n f [x] st = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok r =>
      rcases canon' h1 with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
      · dsimp only
        exact ih.traverseVals f xs (w :: acc) a b e s1 hf (fun y hy => hxs y (by simp [hy]))
          (fun y hy => by simp at hy; rcases hy with rfl | hy; exact hw; exact hacc y hy)
      · exact SafeR.ok (.err hw)

end

section
variable {M : Model} {P : Prog} {n : Nat}

theorem step_apply (ih : Good M P n) (f : Val) (args : List Val) (qs : List Ty) (r : Ty) (st : St)
    (hf : ValTy (PSig P) f (.fn qs r)) (hargs : ValsTy (PSig P) args qs) :
    SafeR (fun v => ValTy (PSig P) v r) (apply M P (n + 1) f args st).1 := by
  rcases canon' hf with ⟨env, Γ, ps, body, name, r', rfl, henv, hsub, hbody⟩ |
    ⟨p, ps', r', rfl, hp, hsub⟩ | ⟨eff, d, rfl, hd⟩
  · obtain ⟨hlen, hps, hr⟩ := sub_fn_inv hsub
    have hargs' := valsTy_sub hargs hlen.symm hps
    have hl : ps.length = args.length := by
      have := valsTy_length hargs'; simp at this; omega
    simp only [apply, hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    split
    · exact SafeR.rt
    · rw [restoreDepth_fst]
      exact (ih.eval _ _ _ false body r' (envTy_append (envTy_bindParams hargs') henv) hbody).mono
        (fun v hv => .sub hv hr)
  · obtain ⟨hlen, hps, hr⟩ := sub_fn_inv hsub
    simp only [apply]
    exact (ih.applyPrim p args ps' r' st hp (valsTy_sub hargs hlen.symm hps)).mono
      (fun v hv => .sub hv hr)
  · simp only [apply]
    exact hd

end

theorem concatStrs_ok : ∀ {args : List Val}, (∀ v ∈ args, ∃ s, v = .str s) → ∃ s, concatStrs args = .ok s
  | [], _ => ⟨"", rfl⟩
  | v :: rest, h => by
    obtain ⟨t, rfl⟩ := h v (by simp)
    obtain ⟨s, hs⟩ := concatStrs_ok (args := rest) (fun w hw => h w (by simp [hw]))
    exact ⟨t ++ s, by simp [concatStrs, hs, Except.map]⟩

theorem getD_valTy {Sig : TyEnv} {xs : List Val} {t : Ty} (hxs : ∀ x ∈ xs, ValTy Sig x t) (i : Nat) :
    ValTy Sig (xs.getD i .nil) (Ty.option t) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : xs[i]? with
  | none => exact .sub .nil (.unionR (by simp) (.refl _))
  | some x =>
    exact .sub (hxs x (List.mem_of_getElem? h)) (.unionR (by simp) (.refl _))

theorem listSlice_mem {α : Type} {xs : List α} {a b : Nat} {x : α} (h : x ∈ listSlice xs a b) : x ∈ xs :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

section
variable {M : Model} {P : Prog} {n : Nat}

/-- 2引数の値の列を取り出す。 -/
theorem valsTy_two {Sig : TyEnv} {args : List Val} {t₁ t₂ : Ty} (h : ValsTy Sig args [t₁, t₂]) :
    ∃ x y, args = [x, y] ∧ ValTy Sig x t₁ ∧ ValTy Sig y t₂ := by
  cases h with
  | cons h1 h => cases h with
    | cons h2 h => cases h; exact ⟨_, _, rfl, h1, h2⟩

theorem valsTy_one {Sig : TyEnv} {args : List Val} {t₁ : Ty} (h : ValsTy Sig args [t₁]) :
    ∃ x, args = [x] ∧ ValTy Sig x t₁ := by
  cases h with
  | cons h1 h => cases h; exact ⟨_, rfl, h1⟩

theorem valsTy_three {Sig : TyEnv} {args : List Val} {t₁ t₂ t₃ : Ty} (h : ValsTy Sig args [t₁, t₂, t₃]) :
    ∃ x y z, args = [x, y, z] ∧ ValTy Sig x t₁ ∧ ValTy Sig y t₂ ∧ ValTy Sig z t₃ := by
  cases h with
  | cons h1 h => cases h with
    | cons h2 h => cases h with
      | cons h3 h => cases h; exact ⟨_, _, _, rfl, h1, h2, h3⟩

theorem ofDec_safe {Sig : TyEnv} (x : Except Decimal.Err Int) :
    SafeR (fun v => ValTy Sig v .dec) (ofDec x) := by
  cases x with
  | ok d => exact .dec d
  | error e => cases e <;> exact SafeR.rt

theorem str_sub {Sig : TyEnv} (s : String) : ValTy Sig (.str s) .str := .sub (.str s) (.litStr s)

theorem step_applyPrim (ih : Good M P n) (p : Prim) (args : List Val) (ps : List Ty) (r : Ty) (st : St)
    (hp : PrimTy p (.fn ps r)) (hargs : ValsTy (PSig P) args ps) :
    SafeR (fun v => ValTy (PSig P) v r) (applyPrim M P (n + 1) p args st).1 := by
  cases hp with
  | @arithNum p hm =>
    obtain ⟨x, y, rfl, hx, hy⟩ := valsTy_two hargs
    obtain ⟨a, rfl⟩ := canon' hx
    obtain ⟨b, rfl⟩ := canon' hy
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [applyPrim, prim1, SafeR] <;> exact .num _
  | @cmpNum p hm =>
    obtain ⟨x, y, rfl, hx, hy⟩ := valsTy_two hargs
    obtain ⟨a, rfl⟩ := canon' hx
    obtain ⟨b, rfl⟩ := canon' hy
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp [applyPrim, prim1, SafeR] <;> exact .bool _
  | @arithDec p hm =>
    obtain ⟨x, y, rfl, hx, hy⟩ := valsTy_two hargs
    obtain ⟨a, rfl⟩ := canon' hx
    obtain ⟨b, rfl⟩ := canon' hy
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp only [applyPrim, prim1] <;> exact ofDec_safe _
  | @cmpDec p hm =>
    obtain ⟨x, y, rfl, hx, hy⟩ := valsTy_two hargs
    obtain ⟨a, rfl⟩ := canon' hx
    obtain ⟨b, rfl⟩ := canon' hy
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp [applyPrim, prim1, SafeR] <;> exact .bool _
  | eq t =>
    obtain ⟨x, y, rfl, _, _⟩ := valsTy_two hargs
    simp [applyPrim, prim1, SafeR]; exact .bool _
  | abs =>
    obtain ⟨x, rfl, hx⟩ := valsTy_one hargs
    obtain ⟨a, rfl⟩ := canon' hx
    simp [applyPrim, prim1, SafeR]; exact .num _
  | not =>
    obtain ⟨x, rfl, hx⟩ := valsTy_one hargs
    obtain ⟨a, rfl⟩ := canon' hx
    simp [applyPrim, prim1, SafeR]; exact .bool _
  | str t =>
    obtain ⟨x, rfl, _⟩ := valsTy_one hargs
    simp [applyPrim, prim1, SafeR]; exact str_sub _
  | strConcat k =>
    have hall := valsTy_mem hargs
    obtain ⟨s, hs⟩ := concatStrs_ok (fun v hv => canon' (hall v hv))
    simp [applyPrim, prim1, hs, Except.map, SafeR]; exact str_sub _
  | strSlice =>
    obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := valsTy_three hargs
    obtain ⟨s, rfl⟩ := canon' hx
    obtain ⟨i, rfl⟩ := canon' hy
    obtain ⟨j, rfl⟩ := canon' hz
    simp [applyPrim, prim1, SafeR]; exact str_sub _
  | len =>
    obtain ⟨x, rfl, hx⟩ := valsTy_one hargs
    obtain ⟨s, rfl⟩ := canon' hx
    simp [applyPrim, prim1, SafeR]; exact .num _
  | contains =>
    obtain ⟨x, y, rfl, hx, hy⟩ := valsTy_two hargs
    obtain ⟨a, rfl⟩ := canon' hx
    obtain ⟨b, rfl⟩ := canon' hy
    simp [applyPrim, prim1, SafeR]; exact .bool _
  | split =>
    obtain ⟨x, y, rfl, hx, hy⟩ := valsTy_two hargs
    obtain ⟨a, rfl⟩ := canon' hx
    obtain ⟨b, rfl⟩ := canon' hy
    simp [applyPrim, prim1, SafeR]
    exact .arr (fun v hv => by simp at hv; obtain ⟨s, _, rfl⟩ := hv; exact str_sub _)
  | array k t =>
    simp [applyPrim, prim1, SafeR]
    exact .arr (valsTy_mem hargs)
  | nth t =>
    obtain ⟨x, y, rfl, hx, hy⟩ := valsTy_two hargs
    obtain ⟨xs, rfl, hxs⟩ := canon' hx
    obtain ⟨i, rfl⟩ := canon' hy
    simp only [applyPrim, prim1]
    split
    · exact getD_valTy hxs _
    · exact .sub .nil (.unionR (by simp) (.refl _))
  | count t =>
    obtain ⟨x, rfl, hx⟩ := valsTy_one hargs
    obtain ⟨xs, rfl, _⟩ := canon' hx
    simp [applyPrim, prim1, SafeR]; exact .num _
  | slice t =>
    obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := valsTy_three hargs
    obtain ⟨xs, rfl, hxs⟩ := canon' hx
    obtain ⟨i, rfl⟩ := canon' hy
    obtain ⟨j, rfl⟩ := canon' hz
    simp [applyPrim, prim1, SafeR]
    exact .arr (fun v hv => hxs v (listSlice_mem hv))
  | push t =>
    obtain ⟨x, y, rfl, hx, hy⟩ := valsTy_two hargs
    obtain ⟨xs, rfl, hxs⟩ := canon' hx
    simp [applyPrim, prim1, SafeR]
    exact .arr (fun v hv => by simp at hv; rcases hv with hv | rfl; exact hxs v hv; exact hy)
  | concat t =>
    obtain ⟨x, y, rfl, hx, hy⟩ := valsTy_two hargs
    obtain ⟨xs, rfl, hxs⟩ := canon' hx
    obtain ⟨ys, rfl, hys⟩ := canon' hy
    simp [applyPrim, prim1, SafeR]
    exact .arr (fun v hv => by simp at hv; rcases hv with hv | hv; exact hxs v hv; exact hys v hv)
  | map a b =>
    obtain ⟨x, f, rfl, hx, hf⟩ := valsTy_two hargs
    obtain ⟨xs, rfl, hxs⟩ := canon' hx
    simp only [applyPrim]
    have h := ih.mapVals f xs a b st hf hxs
    generalize mapVals M P n f xs st = A at h ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => exact SafeR.err h
    | ok rs => exact SafeR.ok (.arr h)
  | filter a =>
    obtain ⟨x, f, rfl, hx, hf⟩ := valsTy_two hargs
    obtain ⟨xs, rfl, hxs⟩ := canon' hx
    simp only [applyPrim]
    have h := ih.filterVals f xs a st hf hxs
    generalize filterVals M P n f xs st = A at h ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => exact SafeR.err h
    | ok rs => exact SafeR.ok (.arr h)
  | foldLeft a _ =>
    obtain ⟨x, init, f, rfl, hx, hinit, hf⟩ := valsTy_three hargs
    obtain ⟨xs, rfl, hxs⟩ := canon' hx
    simp only [applyPrim]
    exact ih.foldVals f init xs a r st hf hinit hxs
  | find a =>
    obtain ⟨x, f, rfl, hx, hf⟩ := valsTy_two hargs
    obtain ⟨xs, rfl, hxs⟩ := canon' hx
    simp only [applyPrim]
    exact ih.searchVals .find f xs a st hf hxs
  | any a =>
    obtain ⟨x, f, rfl, hx, hf⟩ := valsTy_two hargs
    obtain ⟨xs, rfl, hxs⟩ := canon' hx
    simp only [applyPrim]
    exact ih.searchVals .any f xs a st hf hxs
  | all a =>
    obtain ⟨x, f, rfl, hx, hf⟩ := valsTy_two hargs
    obtain ⟨xs, rfl, hxs⟩ := canon' hx
    simp only [applyPrim]
    exact ih.searchVals .all f xs a st hf hxs
  | ok a e =>
    obtain ⟨x, rfl, hx⟩ := valsTy_one hargs
    simp [applyPrim, prim1, SafeR]; exact .ok hx
  | err a e =>
    obtain ⟨x, rfl, hx⟩ := valsTy_one hargs
    simp [applyPrim, prim1, SafeR]; exact .err hx
  | bind a b e =>
    obtain ⟨x, f, rfl, hx, hf⟩ := valsTy_two hargs
    rcases canon' hx with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
    · simp only [applyPrim]
      exact ih.apply f [w] [a] (.res b e) st hf (.cons hw .nil)
    · simp only [applyPrim]
      exact SafeR.ok (.err hw)
  | mapResult a b e =>
    obtain ⟨x, f, rfl, hx, hf⟩ := valsTy_two hargs
    rcases canon' hx with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
    · simp only [applyPrim]
      have h := ih.apply f [w] [a] b st hf (.cons hw .nil)
      generalize apply M P n f [w] st = A at h ⊢
      obtain ⟨r1, s1⟩ := A
      cases r1 with
      | error e => exact SafeR.err h
      | ok v => exact SafeR.ok (.ok h)
    · simp only [applyPrim]
      exact SafeR.ok (.err hw)
  | traverse a b e =>
    obtain ⟨x, f, rfl, hx, hf⟩ := valsTy_two hargs
    obtain ⟨xs, rfl, hxs⟩ := canon' hx
    simp only [applyPrim]
    exact ih.traverseVals f xs [] a b e st hf hxs (by simp)
  | toDec =>
    obtain ⟨x, rfl, hx⟩ := valsTy_one hargs
    obtain ⟨a, rfl⟩ := canon' hx
    simp only [applyPrim, prim1]
    split
    · split
      · exact SafeR.ok (.dec _)
      · exact SafeR.rt
    · exact SafeR.rt
  | toNum =>
    obtain ⟨x, rfl, hx⟩ := valsTy_one hargs
    obtain ⟨a, rfl⟩ := canon' hx
    simp [applyPrim, prim1, SafeR]; exact .num _

end

section
variable {M : Model} {P : Prog} {n : Nat}

theorem step_evalList (ih : Good M P n) (env : Env) (Γ : TyEnv) (st : St) (es : List Expr) (ts : List Ty)
    (henv : EnvTy (PSig P) env Γ) (hl : HasTypeList (PSig P) Γ es ts) :
    SafeR (fun vs => ValsTy (PSig P) vs ts) (evalList M P (n + 1) env st es).1 := by
  cases hl with
  | nil => simp [evalList, SafeR]; exact .nil
  | @cons _ e es t ts he hes =>
    simp only [evalList]
    have h1 := ih.eval env Γ st false e t henv he
    rw [← restoreDepth_fst st] at h1
    generalize restoreDepth st (eval M P n env st false e) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok v =>
      dsimp only
      have h2 := ih.evalList env Γ s1 es ts henv hes
      generalize evalList M P n env s1 es = B at h2 ⊢
      obtain ⟨r2, s2⟩ := B
      cases r2 with
      | error h => exact SafeR.err h2
      | ok vs => exact SafeR.ok (.cons h1 h2)

theorem step_evalDo (ih : Good M P n) (env vars : Env) (Γ : TyEnv) (st : St)
    (binds : List (Option String × Expr)) (e : Ty) (Γ' : TyEnv)
    (henv : EnvTy (PSig P) (vars ++ env) Γ) (hd : HasTypeDo (PSig P) Γ binds e Γ') :
    SafeR (fun r => match r with
      | .inl v => ∀ t, ValTy (PSig P) v (.res t e)
      | .inr vars' => EnvTy (PSig P) (vars' ++ env) Γ') (evalDo M P (n + 1) env vars st binds).1 := by
  cases hd with
  | nil => simp [evalDo, SafeR]; exact henv
  | @some _ x rhs rest ti _ _ hr hrest =>
    simp only [evalDo]
    have h1 := ih.eval (vars ++ env) Γ st false rhs (.res ti e) henv hr
    rw [← restoreDepth_fst st] at h1
    generalize restoreDepth st (eval M P n (vars ++ env) st false rhs) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok v =>
      rcases canon' h1 with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
      · dsimp only
        exact ih.evalDo env ((x, w) :: vars) ((x, ti) :: Γ) s1 rest e Γ' (.cons hw henv) hrest
      · exact SafeR.ok (fun t => .err hw)
  | @none _ rhs rest ti _ _ hr hrest =>
    simp only [evalDo]
    have h1 := ih.eval (vars ++ env) Γ st false rhs (.res ti e) henv hr
    rw [← restoreDepth_fst st] at h1
    generalize restoreDepth st (eval M P n (vars ++ env) st false rhs) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok v =>
      rcases canon' h1 with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
      · dsimp only
        exact ih.evalDo env vars Γ s1 rest e Γ' henv hrest
      · exact SafeR.ok (fun t => .err hw)

end

section
variable {M : Model} {P : Prog} {n : Nat}

theorem step_eval (ih : Good M P n) (hP : ProgTy P) (env : Env) (Γ : TyEnv) (st : St) (entered : Bool)
    (e : Expr) (T : Ty) (henv : EnvTy (PSig P) env Γ) (he : HasType (PSig P) Γ e T) :
    SafeR (fun v => ValTy (PSig P) v T) (eval M P (n + 1) env st entered e).1 := by
  cases e with
  | lit l =>
    simp only [eval]; exact SafeR.ok (.sub (lit_valTy l) (inv_lit he rfl))
  | var x =>
    simp only [eval]
    rcases inv_var he rfl with ⟨t, hg, hs⟩ | ⟨hn, t, hg, hs⟩
    · obtain ⟨v, hv, hvt⟩ := envTy_lookup henv hg
      have : lookupVar P env x = some v := by simp [lookupVar, hv]
      rw [this]; exact SafeR.ok (.sub hvt hs)
    · have hn' := envTy_lookup_none henv hn
      obtain ⟨v, hv, hvt⟩ := global_valTy hP hg
      have : lookupVar P env x = some v := by simp [lookupVar, hn', hv]
      rw [this]; exact SafeR.ok (.sub hvt hs)
  | prim p =>
    obtain ⟨t, hp, hs⟩ := inv_prim he rfl
    simp only [eval]; exact SafeR.ok (.sub (.prim hp) hs)
  | lam ps ret body pure =>
    obtain ⟨hb, hs⟩ := inv_lam he rfl
    simp only [eval]; exact SafeR.ok (.sub (.clo henv hb) hs)
  | app f args =>
    obtain ⟨ps, r, hf, ha, hs⟩ := inv_app he rfl
    simp only [eval]
    have h1 := ih.eval env Γ st false f (.fn ps r) henv hf
    rw [← restoreDepth_fst st] at h1
    generalize restoreDepth st (eval M P n env st false f) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok fv =>
      dsimp only
      have h2 := ih.evalList env Γ s1 args ps henv ha
      generalize evalList M P n env s1 args = B at h2 ⊢
      obtain ⟨r2, s2⟩ := B
      cases r2 with
      | error h => exact SafeR.err h2
      | ok argv =>
        dsimp only
        cases fv <;> try (exact (ih.apply _ argv ps r s2 h1 h2).mono (fun v hv => .sub hv hs))
        rename_i cenv cps body name
        rcases canon' h1 with ⟨env', Γc, cps', body', name', r', heq, hce, hsub, hb⟩ |
          ⟨_, _, _, heq, _⟩ | ⟨_, _, heq, _⟩
        · cases heq
          obtain ⟨hlen, hps, hr⟩ := sub_fn_inv hsub
          have hargs' := valsTy_sub h2 hlen.symm hps
          have hl : cps.length = argv.length := by
            have := valsTy_length hargs'; simp at this; omega
          simp only [hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          split
          · exact SafeR.rt
          · exact (ih.eval _ _ _ _ body r' (envTy_append (envTy_bindParams hargs') hce) hb).mono
              (fun v hv => .sub (.sub hv hr) hs)
        · cases heq
        · cases heq
  | let_ x rhs body =>
    obtain ⟨t₁, t, hr, hb, hs⟩ := inv_let he rfl
    simp only [eval]
    have h1 := ih.eval env Γ st false rhs t₁ henv hr
    rw [← restoreDepth_fst st] at h1
    generalize restoreDepth st (eval M P n env st false rhs) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok v =>
      dsimp only
      exact (ih.eval ((x, v) :: env) ((x, t₁) :: Γ) s1 entered body t (.cons h1 henv) hb).mono
        (fun w hw => .sub hw hs)
  | ite c th el =>
    obtain ⟨t, hc, ht, hel, hs⟩ := inv_ite he rfl
    simp only [eval]
    have h1 := ih.eval env Γ st false c .bool henv hc
    rw [← restoreDepth_fst st] at h1
    generalize restoreDepth st (eval M P n env st false c) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok v =>
      obtain ⟨b, rfl⟩ := canon' h1
      cases b
      · dsimp only
        exact (ih.eval env Γ s1 entered el t henv hel).mono (fun w hw => .sub hw hs)
      · dsimp only
        exact (ih.eval env Γ s1 entered th t henv ht).mono (fun w hw => .sub hw hs)
  | match_ sc arms =>
    obtain ⟨S, t, hsc, harms, hex, hs⟩ := inv_match he rfl
    simp only [eval]
    have h1 := ih.eval env Γ st false sc S henv hsc
    rw [← restoreDepth_fst st] at h1
    generalize restoreDepth st (eval M P n env st false sc) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok sv =>
      dsimp only
      obtain ⟨⟨body, bs⟩, hfa⟩ := exhaustive_findArm (M := M) hex h1
      rw [hfa]
      dsimp only
      obtain ⟨p, hmem, hm⟩ := findArm_spec hfa
      obtain ⟨Δ, hpt, hbody⟩ := arms_mem harms hmem
      have hbs := patTy_sound hpt h1 .nil hm
      exact (ih.eval (bs ++ env) (Δ ++ Γ) s1 entered body t (envTy_append hbs henv) hbody).mono
        (fun w hw => .sub hw hs)
  | obj fs =>
    obtain ⟨ts, _, hl, hs⟩ := inv_obj he rfl
    simp only [eval]
    have h1 := ih.evalList env Γ st (fs.map Prod.snd) ts henv hl
    generalize evalList M P n env st (fs.map Prod.snd) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok vs => exact SafeR.ok (.sub (obj_valTy h1) hs)
  | field o name =>
    rcases inv_field he rfl with ⟨tfs, t, ho, hget, hs⟩ | ⟨tfss, t, ho, hget, hs⟩
    · simp only [eval]
      have h1 := ih.eval env Γ st false o (.obj tfs) henv ho
      rw [← restoreDepth_fst st] at h1
      generalize restoreDepth st (eval M P n env st false o) = A at h1 ⊢
      obtain ⟨r1, s1⟩ := A
      cases r1 with
      | error h => exact SafeR.err h1
      | ok v =>
        obtain ⟨fs, rfl, hk, hf⟩ := canon' h1
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hk name t hget)
        dsimp only
        rw [hw]
        exact SafeR.ok (.sub (hf name t w hget hw) hs)
    · simp only [eval]
      have h1 := ih.eval env Γ st false o _ henv ho
      rw [← restoreDepth_fst st] at h1
      generalize restoreDepth st (eval M P n env st false o) = A at h1 ⊢
      obtain ⟨r1, s1⟩ := A
      cases r1 with
      | error h => exact SafeR.err h1
      | ok v =>
        obtain ⟨m, hm, hvm⟩ := canon' h1
        simp at hm
        obtain ⟨tfs, htfs, rfl⟩ := hm
        obtain ⟨fs, rfl, hk, hf⟩ := canon' hvm
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hk name t (hget tfs htfs))
        dsimp only
        rw [hw]
        exact SafeR.ok (.sub (hf name t w (hget tfs htfs) hw) hs)
  | effectCall host eff args => exact (inv_effectCall he rfl).elim
  | do_ binds body =>
    obtain ⟨Γ', t, e', hd, hb, hs⟩ := inv_do he rfl
    simp only [eval]
    have h1 := ih.evalDo env [] Γ st binds e' Γ' (by simpa using henv) hd
    generalize evalDo M P n env [] st binds = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error h => exact SafeR.err h1
    | ok r =>
      cases r with
      | inl early => exact SafeR.ok (.sub (h1 t) hs)
      | inr vars =>
        dsimp only
        exact (ih.eval (vars ++ env) Γ' s1 entered body (.res t e') h1 hb).mono (fun w hw => .sub hw hs)

theorem good_succ (hP : ProgTy P) (ih : Good M P n) : Good M P (n + 1) where
  eval := step_eval ih hP
  evalList := step_evalList ih
  evalDo := step_evalDo ih
  apply := step_apply ih
  applyPrim := step_applyPrim ih
  mapVals := step_mapVals ih
  filterVals := step_filterVals ih
  foldVals := step_foldVals ih
  searchVals := step_searchVals ih
  traverseVals := step_traverseVals ih

theorem good (hP : ProgTy P) : ∀ n, Good M P n
  | 0 => good_zero M P
  | n + 1 => good_succ hP (good hP n)

end

/-! ## 主定理 -/

/-- **型安全性**（純粋な部分）: 型の付いたプログラムの、型の付いた式を、どの `Model`・燃料・状態で評価しても、
    結果は型の誤り（wrong）ではなく、値ならその型を持つ。 -/
theorem type_safety (M : Model) {P : Prog} (hP : ProgTy P) {Γ : TyEnv} {env : Env} {e : Expr} {T : Ty}
    (henv : EnvTy (PSig P) env Γ) (he : HasType (PSig P) Γ e T) (n : Nat) (st : St) (entered : Bool) :
    SafeR (fun v => ValTy (PSig P) v T) (eval M P n env st entered e).1 :=
  (good hP n).eval env Γ st entered e T henv he

/-- **進行**: 型の付いた閉じた式の評価は wrong にならない（値・許された実行時エラー・燃料切れのどれか）。 -/
theorem progress (M : Model) {P : Prog} (hP : ProgTy P) {e : Expr} {T : Ty}
    (he : HasType (PSig P) [] e T) (n : Nat) :
    ∀ msg, (run M P n e).1 ≠ .error (.wrong msg) :=
  (type_safety M hP .nil he n {} false).not_wrong

/-- **保存**: 型の付いた閉じた式が値に評価されれば、その値は同じ型を持つ。 -/
theorem preservation (M : Model) {P : Prog} (hP : ProgTy P) {e : Expr} {T : Ty}
    (he : HasType (PSig P) [] e T) (n : Nat) {v : Val} (hv : (run M P n e).1 = .ok v) :
    ValTy (PSig P) v T := by
  have h := type_safety M hP .nil he n {} false
  unfold run at hv
  rw [hv] at h
  exact h

end UmeLisp
