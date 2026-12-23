import UmeLisp.Safety.Soundness
/-!
# 純粋な関数はエフェクトを起こさない（ステージ5、仕様 §7.2・§7.4）

仕様 §7.2 は `eff(defn f) = ∅` とする。評価器での意味は「host 呼び出しの記録（`St.log`）が増えない」。

この性質は構文だけでは成り立たない。関数型にエフェクトが現れないため、host の関数値
（`Val.hostFn`）を引数や obj のフィールドとして受け取れば、`defn` の中からでも呼べてしまう
（実装で確認した反例 E1〜E3、報告書を参照）。そこで次の 2 つを前提にして示す。

- 式とプログラムの本体に EffectCall がない（`Expr.noEff`。§7.4 の 1 が検査すること）
- 環境の値に host の関数値が含まれない（`HF`。閉包はその環境と本体も含めて）

`pure_no_effect`: この前提の下で、どの燃料・どの Model でも評価は記録を変えず、値は `HF` のまま。
`effect_leak`: 前提の 2 つ目を外すと、型の付いた純粋な式が host を呼べる（反例の形式化）。
-/
namespace UmeLisp

mutual
/-- 式に EffectCall がない。 -/
def Expr.noEff : Expr → Bool
  | .lit _ | .var _ | .prim _ => true
  | .lam _ _ b _ => b.noEff
  | .app f args => f.noEff && Expr.noEffL args
  | .let_ _ r b => r.noEff && b.noEff
  | .ite c t e => c.noEff && t.noEff && e.noEff
  | .match_ s arms => s.noEff && Expr.noEffArms arms
  | .obj fs => Expr.noEffFields fs
  | .field e _ => e.noEff
  | .effectCall _ _ _ => false
  | .do_ bs b => Expr.noEffBinds bs && b.noEff
def Expr.noEffL : List Expr → Bool
  | [] => true
  | e :: es => e.noEff && Expr.noEffL es
def Expr.noEffArms : List (Pat × Expr) → Bool
  | [] => true
  | (_, e) :: as => e.noEff && Expr.noEffArms as
def Expr.noEffFields : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: fs => e.noEff && Expr.noEffFields fs
def Expr.noEffBinds : List (Option String × Expr) → Bool
  | [] => true
  | (_, e) :: bs => e.noEff && Expr.noEffBinds bs
end

/-- host の関数値を含まない値。 -/
inductive HF : Val → Prop where
  | num (x : Float) : HF (.num x)
  | dec (x : Int) : HF (.dec x)
  | str (s : String) : HF (.str s)
  | bool (b : Bool) : HF (.bool b)
  | nil : HF .nil
  | arr {xs : List Val} : (∀ x ∈ xs, HF x) → HF (.arr xs)
  | obj {fs : List (String × Val)} : (∀ kv ∈ fs, HF kv.2) → HF (.obj fs)
  | ok {v : Val} : HF v → HF (.ok v)
  | err {v : Val} : HF v → HF (.err v)
  | prim (p : Prim) : HF (.prim p)
  | clo {env : Env} {ps body name} : (∀ kv ∈ env, HF kv.2) → body.noEff = true → HF (.clo env ps body name)

def HFEnv (env : Env) : Prop := ∀ kv ∈ env, HF kv.2

/-- プログラムの本体に EffectCall がない。 -/
def ProgNoEff (P : Prog) : Prop := ∀ d ∈ P, d.body.noEff = true

/-- 評価結果の主張: 記録は変わらず、値なら Q を満たす。 -/
def CleanR {α : Type} (Q : α → Prop) (st : St) (r : Res α) : Prop :=
  r.2.log = st.log ∧ ∀ v, r.1 = .ok v → Q v

/-! ## 補題 -/

theorem noEffL_mem : ∀ {es : List Expr} {e : Expr}, Expr.noEffL es = true → e ∈ es → e.noEff = true
  | e' :: es, e, h, hm => by
    simp only [Expr.noEffL, Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm => exact noEffL_mem h.2 hm

theorem noEffFields_map : ∀ {fs : List (String × Expr)}, Expr.noEffFields fs = true → Expr.noEffL (fs.map Prod.snd) = true
  | [], _ => rfl
  | (_, e) :: fs, h => by
    simp only [Expr.noEffFields, Bool.and_eq_true] at h
    simp [Expr.noEffL, h.1, noEffFields_map h.2]

theorem noEffArms_mem : ∀ {arms : List (Pat × Expr)} {p : Pat} {e : Expr}, Expr.noEffArms arms = true →
    (p, e) ∈ arms → e.noEff = true
  | (_, e') :: as, p, e, h, hm => by
    simp only [Expr.noEffArms, Bool.and_eq_true] at h
    cases hm with
    | head => exact h.1
    | tail _ hm => exact noEffArms_mem h.2 hm

theorem hf_assocGet {α : Type} : ∀ {l : List (String × α)} {k : String} {v : α}, assocGet l k = some v → (k, v) ∈ l
  | (k', v') :: rest, k, v, h => by
    simp only [assocGet] at h
    split at h
    · rename_i he; cases h; subst he; simp
    · exact List.mem_cons_of_mem _ (hf_assocGet h)

theorem hfEnv_append {a b : Env} (ha : HFEnv a) (hb : HFEnv b) : HFEnv (a ++ b) := by
  intro kv hkv; rcases List.mem_append.mp hkv with h | h
  · exact ha kv h
  · exact hb kv h

theorem hfEnv_bindParams {ps : List (String × Ty)} {args : List Val} (h : ∀ a ∈ args, HF a) :
    HFEnv (bindParams ps args) := by
  intro kv hkv
  simp only [bindParams, List.mem_reverse] at hkv
  obtain ⟨k, v⟩ := kv
  exact h v (List.of_mem_zip hkv).2

theorem assocInsert_mem {α : Type} : ∀ {l : List (String × α)} {x kv : String × α},
    kv ∈ assocInsert l x → kv ∈ l ∨ kv = x
  | [], x, kv, h => by simp [assocInsert] at h; exact .inr h
  | (k, v) :: rest, (y, w), kv, h => by
    simp only [assocInsert] at h
    split at h
    · simp only [List.mem_cons] at h
      rcases h with h | h
      · exact .inr h
      · exact .inl (List.mem_cons_of_mem _ h)
    · split at h
      · simp only [List.mem_cons] at h
        rcases h with h | h | h
        · exact .inr h
        · exact .inl (by simp [h])
        · exact .inl (List.mem_cons_of_mem _ h)
      · simp only [List.mem_cons] at h
        rcases h with h | h
        · exact .inl (by simp [h])
        · rcases assocInsert_mem h with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact .inr h

theorem objOf_hf_aux : ∀ (kvs acc : List (String × Val)), (∀ kv ∈ acc, HF kv.2) → (∀ kv ∈ kvs, HF kv.2) →
    ∀ kv ∈ kvs.foldl assocInsert acc, HF kv.2
  | [], acc, ha, _ => ha
  | x :: xs, acc, ha, hx => by
    simp only [List.foldl]
    apply objOf_hf_aux xs
    · intro kv hkv
      rcases assocInsert_mem hkv with h | h
      · exact ha kv h
      · subst h; exact hx kv (by simp)
    · intro kv hkv; exact hx kv (by simp [hkv])

theorem objOf_hf {kvs : List (String × Val)} (h : ∀ kv ∈ kvs, HF kv.2) : HF (.obj (objOf kvs)) :=
  .obj (objOf_hf_aux kvs [] (by simp) h)

theorem lit_hf (l : Lit) : HF l.toVal := by cases l <;> constructor

theorem lookupVar_hf {P : Prog} (hP : ProgNoEff P) {env : Env} (henv : HFEnv env) {x : String} {v : Val}
    (h : lookupVar P env x = some v) : HF v := by
  simp only [lookupVar] at h
  cases hx : assocGet env x with
  | some w =>
    rw [hx] at h; have hw := Option.some.inj h; subst hw; exact henv (x, w) (hf_assocGet hx)
  | none =>
    rw [hx] at h
    simp only [globalVal, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact .clo (by simp) (hP d (List.mem_of_find?_eq_some hd))

mutual
theorem matchPat_hf (M : Model) : ∀ (p : Pat) (v : Val) (bs bs' : Env), HF v → HFEnv bs →
    matchPat M p v bs = some bs' → HFEnv bs'
  | .wild, _, bs, bs', _, hbs, h => by simp [matchPat] at h; subst h; exact hbs
  | .var x, v, bs, bs', hv, hbs, h => by
    simp [matchPat] at h; subst h
    intro kv hkv; simp only [List.mem_cons] at hkv
    rcases hkv with rfl | h
    · exact hv
    · exact hbs kv h
  | .lit _, _, bs, bs', _, hbs, h => by
    simp only [matchPat] at h; split at h
    · cases h; exact hbs
    · cases h
  | .or alts, v, bs, bs', hv, hbs, h => by
    simp only [matchPat, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    exact hfEnv_append (matchOr_hf M alts v e hv he) hbs
  | .obj fs, v, bs, bs', hv, hbs, h => by
    cases v <;> simp only [matchPat] at h <;> try cases h
    rename_i o
    cases hv with
    | obj ho => exact matchObj_hf M fs o bs bs' ho hbs h
  | .arr ps, v, bs, bs', hv, hbs, h => by
    cases v <;> simp only [matchPat] at h <;> try cases h
    rename_i vs
    split at h
    · cases hv with
      | arr hvs => exact matchArr_hf M ps vs bs bs' hvs hbs h
    · cases h
theorem matchOr_hf (M : Model) : ∀ (alts : List Pat) (v : Val) (e : Env), HF v → matchOr M alts v = some e → HFEnv e
  | [], _, _, _, h => by simp [matchOr] at h
  | p :: ps, v, e, hv, h => by
    simp only [matchOr] at h
    split at h
    · rename_i bs hbs; have he := Option.some.inj h; subst he
      exact matchPat_hf M p v [] bs hv (by simp [HFEnv]) hbs
    · exact matchOr_hf M ps v e hv h
theorem matchObj_hf (M : Model) : ∀ (fs : List (String × Pat)) (o : List (String × Val)) (bs bs' : Env),
    (∀ kv ∈ o, HF kv.2) → HFEnv bs → matchObj M fs o bs = some bs' → HFEnv bs'
  | [], _, bs, bs', _, hbs, h => by simp [matchObj] at h; subst h; exact hbs
  | (k, p) :: rest, o, bs, bs', ho, hbs, h => by
    simp only [matchObj] at h
    split at h
    · rename_i w hw
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨e, he, hrest⟩ := h
      have hw' : HF w := ho (k, w) (hf_assocGet hw)
      exact matchObj_hf M rest o e bs' ho (matchPat_hf M p w bs e hw' hbs he) hrest
    · cases h
theorem matchArr_hf (M : Model) : ∀ (ps : List Pat) (vs : List Val) (bs bs' : Env),
    (∀ x ∈ vs, HF x) → HFEnv bs → matchArr M ps vs bs = some bs' → HFEnv bs'
  | [], _, bs, bs', _, hbs, h => by simp [matchArr] at h; subst h; exact hbs
  | _ :: _, [], bs, bs', _, hbs, h => by simp [matchArr] at h; subst h; exact hbs
  | p :: ps, v :: vs, bs, bs', hvs, hbs, h => by
    simp only [matchArr, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, hrest⟩ := h
    exact matchArr_hf M ps vs e bs' (fun x hx => hvs x (by simp [hx]))
      (matchPat_hf M p v bs e (hvs v (by simp)) hbs he) hrest
end

theorem findArm_hf {M : Model} : ∀ {arms : List (Pat × Expr)} {v : Val} {body : Expr} {bs : Env},
    HF v → Expr.noEffArms arms = true → findArm M arms v = some (body, bs) → HFEnv bs ∧ body.noEff = true
  | [], _, _, _, _, _, h => by simp [findArm] at h
  | (p, b) :: rest, v, body, bs, hv, ha, h => by
    simp only [findArm] at h
    simp only [Expr.noEffArms, Bool.and_eq_true] at ha
    cases hm : matchPat M p v [] with
    | some bs' =>
      rw [hm] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨matchPat_hf M p v [] bs' hv (by simp [HFEnv]) hm, ha.1⟩
    | none => rw [hm] at h; exact findArm_hf hv ha.2 h

theorem ofDec_hf {r : Except Decimal.Err Int} {v : Val} (h : ofDec r = .ok v) : HF v := by
  cases r <;> simp [ofDec] at h
  subst h; constructor

theorem arr_of_hf {xs : List Val} (h : HF (.arr xs)) : ∀ x ∈ xs, HF x := by
  cases h with | arr h => exact h

theorem prim1_hf {M : Model} {q : Prim} {args : List Val} {v : Val} (hargs : ∀ a ∈ args, HF a)
    (h : prim1 M q args = .ok v) : HF v := by
  unfold prim1 at h
  split at h <;> (try (cases h; constructor; done))
  case h_1 | h_2 | h_3 | h_4 => exact ofDec_hf h
  case h_24 =>
    cases hc : concatStrs args <;> simp [hc, Except.map] at h
    subst h; constructor
  case h_28 =>
    simp only [Except.ok.injEq] at h; subst h
    exact .arr (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; constructor)
  case h_29 => simp only [Except.ok.injEq] at h; subst h; exact .arr hargs
  case h_30 xs i =>
    have hxs := arr_of_hf (hargs (.arr xs) (by simp))
    split at h
    · simp only [Except.ok.injEq] at h; subst h
      rw [List.getD_eq_getElem?_getD]
      cases hi : xs[i.toUInt64.toNat]? with
      | none => constructor
      | some x => exact hxs x (List.mem_of_getElem? hi)
    · simp only [Except.ok.injEq] at h; subst h; constructor
  case h_32 xs i j =>
    have hxs := arr_of_hf (hargs (.arr xs) (by simp))
    revert h; cases sliceBounds xs.length i j; intro h
    simp only [Except.ok.injEq] at h; subst h
    exact .arr (fun x hx => hxs x (listSlice_mem hx))
  case h_33 xs w =>
    have hxs := arr_of_hf (hargs (.arr xs) (by simp))
    have hw := hargs w (by simp)
    simp only [Except.ok.injEq] at h; subst h
    refine .arr (fun x hx => ?_)
    rcases List.mem_append.mp hx with h | h
    · exact hxs x h
    · simp at h; subst h; exact hw
  case h_34 xs ys =>
    have hxs := arr_of_hf (hargs (.arr xs) (by simp))
    have hys := arr_of_hf (hargs (.arr ys) (by simp))
    simp only [Except.ok.injEq] at h; subst h
    refine .arr (fun x hx => ?_)
    rcases List.mem_append.mp hx with h | h
    · exact hxs x h
    · exact hys x h
  case h_35 w => simp only [Except.ok.injEq] at h; subst h; exact .ok (hargs w (by simp))
  case h_36 w => simp only [Except.ok.injEq] at h; subst h; exact .err (hargs w (by simp))
  case h_37 =>
    split at h
    · split at h
      · simp only [Except.ok.injEq] at h; subst h; constructor
      · cases h
    · cases h
  case h_39 => simp [wrong] at h

/-! ## 主定理 -/

theorem cleanR_restore {α : Type} {Q : α → Prop} {st st' : St} {r : Res α} (h : CleanR Q st r) :
    CleanR Q st (restoreDepth st' r) := h

theorem cleanR_err {α : Type} {Q : α → Prop} {st : St} {s : St} {e : Halt} (h : s.log = st.log) :
    CleanR Q st (.error e, s) := ⟨h, fun _ h' => by cases h'⟩

theorem cleanR_ok {α : Type} {Q : α → Prop} {st : St} {s : St} {v : α} (h : s.log = st.log) (hq : Q v) :
    CleanR Q st (.ok v, s) := ⟨h, fun _ h' => by cases h'; exact hq⟩

theorem cleanR_trans {α : Type} {Q : α → Prop} {st s1 : St} {r : Res α} (h1 : s1.log = st.log)
    (h : CleanR Q s1 r) : CleanR Q st r := ⟨h.1.trans h1, h.2⟩

def AllHF (vs : List Val) : Prop := ∀ v ∈ vs, HF v

section
variable (M : Model) (P : Prog)

structure Clean (n : Nat) : Prop where
  eval : ∀ (env : Env) (st : St) (entered : Bool) (e : Expr), HFEnv env → e.noEff = true →
    CleanR HF st (UmeLisp.eval M P n env st entered e)
  evalList : ∀ (env : Env) (st : St) (es : List Expr), HFEnv env → Expr.noEffL es = true →
    CleanR AllHF st (UmeLisp.evalList M P n env st es)
  evalDo : ∀ (env vars : Env) (st : St) (bs : List (Option String × Expr)), HFEnv env → HFEnv vars →
    Expr.noEffBinds bs = true →
    CleanR (fun r => match r with | .inl v => HF v | .inr vs => HFEnv vs) st (UmeLisp.evalDo M P n env vars st bs)
  apply : ∀ (f : Val) (args : List Val) (st : St), HF f → AllHF args → CleanR HF st (UmeLisp.apply M P n f args st)
  applyPrim : ∀ (p : Prim) (args : List Val) (st : St), AllHF args → CleanR HF st (UmeLisp.applyPrim M P n p args st)
  mapVals : ∀ (f : Val) (xs : List Val) (st : St), HF f → AllHF xs → CleanR AllHF st (UmeLisp.mapVals M P n f xs st)
  filterVals : ∀ (f : Val) (xs : List Val) (st : St), HF f → AllHF xs →
    CleanR AllHF st (UmeLisp.filterVals M P n f xs st)
  foldVals : ∀ (f acc : Val) (xs : List Val) (st : St), HF f → HF acc → AllHF xs →
    CleanR HF st (UmeLisp.foldVals M P n f acc xs st)
  searchVals : ∀ (k : Search) (f : Val) (xs : List Val) (st : St), HF f → AllHF xs →
    CleanR HF st (UmeLisp.searchVals M P n k f xs st)
  traverseVals : ∀ (f : Val) (xs acc : List Val) (st : St), HF f → AllHF xs → AllHF acc →
    CleanR HF st (UmeLisp.traverseVals M P n f xs acc st)

theorem clean_zero : Clean M P 0 where
  eval := by intros; exact cleanR_err rfl
  evalList := by intros; exact cleanR_err rfl
  evalDo := by intros; exact cleanR_err rfl
  apply := by intros; exact cleanR_err rfl
  applyPrim := by intros; exact cleanR_err rfl
  mapVals := by intros; exact cleanR_err rfl
  filterVals := by intros; exact cleanR_err rfl
  foldVals := by intros; exact cleanR_err rfl
  searchVals := by intros; exact cleanR_err rfl
  traverseVals := by intros; exact cleanR_err rfl
end

section
variable {M : Model} {P : Prog} {n : Nat}

theorem allHF_cons {v : Val} {vs : List Val} : AllHF (v :: vs) ↔ HF v ∧ AllHF vs := by
  simp [AllHF]

theorem cstep_apply (ih : Clean M P n) (f : Val) (args : List Val) (st : St) (hf : HF f) (ha : AllHF args) :
    CleanR HF st (apply M P (n + 1) f args st) := by
  cases hf with
  | prim p => simp only [apply]; exact ih.applyPrim p args st ha
  | clo henv hb =>
    simp only [apply]
    split
    · exact cleanR_err rfl
    · split
      · exact cleanR_err rfl
      · rename_i cenv ps body name _ _
        apply cleanR_restore
        apply cleanR_trans (s1 := if name.isSome = true then { st with depth := st.depth + 1 } else st)
        · split <;> rfl
        · exact ih.eval _ _ _ _ (hfEnv_append (hfEnv_bindParams ha) henv) hb
  | _ => simp only [apply]; exact cleanR_err rfl

theorem cstep_mapVals (ih : Clean M P n) (f : Val) (xs : List Val) (st : St) (hf : HF f) (hxs : AllHF xs) :
    CleanR AllHF st (mapVals M P (n + 1) f xs st) := by
  cases xs with
  | nil => exact cleanR_ok rfl (by simp [AllHF])
  | cons x xs =>
    obtain ⟨hx, hxs⟩ := allHF_cons.mp hxs
    simp only [mapVals]
    have h1 := ih.apply f [x] st hf (allHF_cons.mpr ⟨hx, by simp [AllHF]⟩)
    generalize apply M P n f [x] st = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => (try dsimp only); exact cleanR_err h1.1
    | ok r =>
      try dsimp only
      have h2 := ih.mapVals f xs s1 hf hxs
      generalize mapVals M P n f xs s1 = B at h2 ⊢
      obtain ⟨r2, s2⟩ := B
      cases r2 with
      | error e => (try dsimp only); exact cleanR_err (h2.1.trans h1.1)
      | ok rs => (try dsimp only); exact cleanR_ok (h2.1.trans h1.1) (allHF_cons.mpr ⟨h1.2 r rfl, h2.2 rs rfl⟩)

theorem cstep_filterVals (ih : Clean M P n) (f : Val) (xs : List Val) (st : St) (hf : HF f) (hxs : AllHF xs) :
    CleanR AllHF st (filterVals M P (n + 1) f xs st) := by
  cases xs with
  | nil => exact cleanR_ok rfl (by simp [AllHF])
  | cons x xs =>
    obtain ⟨hx, hxs⟩ := allHF_cons.mp hxs
    simp only [filterVals]
    have h1 := ih.apply f [x] st hf (allHF_cons.mpr ⟨hx, by simp [AllHF]⟩)
    generalize apply M P n f [x] st = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => (try dsimp only); exact cleanR_err h1.1
    | ok r =>
      try dsimp only
      cases r with
      | bool b =>
        try dsimp only
        have h2 := ih.filterVals f xs s1 hf hxs
        generalize filterVals M P n f xs s1 = B at h2 ⊢
        obtain ⟨r2, s2⟩ := B
        cases r2 with
        | error e => (try dsimp only); exact cleanR_err (h2.1.trans h1.1)
        | ok rs =>
          try dsimp only
          refine cleanR_ok (h2.1.trans h1.1) ?_
          have := h2.2 rs rfl
          split
          · exact allHF_cons.mpr ⟨hx, this⟩
          · exact this
      | _ => exact cleanR_err h1.1

theorem cstep_foldVals (ih : Clean M P n) (f acc : Val) (xs : List Val) (st : St) (hf : HF f) (hacc : HF acc)
    (hxs : AllHF xs) : CleanR HF st (foldVals M P (n + 1) f acc xs st) := by
  cases xs with
  | nil => exact cleanR_ok rfl hacc
  | cons x xs =>
    obtain ⟨hx, hxs⟩ := allHF_cons.mp hxs
    simp only [foldVals]
    have h1 := ih.apply f [acc, x] st hf (by simp [AllHF, hacc, hx])
    generalize apply M P n f [acc, x] st = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => (try dsimp only); exact cleanR_err h1.1
    | ok v => (try dsimp only); exact cleanR_trans h1.1 (ih.foldVals f v xs s1 hf (h1.2 v rfl) hxs)

theorem cstep_searchVals (ih : Clean M P n) (k : Search) (f : Val) (xs : List Val) (st : St) (hf : HF f)
    (hxs : AllHF xs) : CleanR HF st (searchVals M P (n + 1) k f xs st) := by
  cases xs with
  | nil => exact cleanR_ok rfl (by cases k <;> constructor)
  | cons x xs =>
    obtain ⟨hx, hxs⟩ := allHF_cons.mp hxs
    simp only [searchVals]
    have h1 := ih.apply f [x] st hf (allHF_cons.mpr ⟨hx, by simp [AllHF]⟩)
    generalize apply M P n f [x] st = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => (try dsimp only); exact cleanR_err h1.1
    | ok r =>
      try dsimp only
      cases r with
      | bool b =>
        try dsimp only
        cases k <;> cases b <;> first
          | exact cleanR_ok h1.1 hx
          | exact cleanR_ok h1.1 (.bool _)
          | exact cleanR_trans h1.1 (ih.searchVals _ f xs s1 hf hxs)
      | _ => exact cleanR_err h1.1

theorem cstep_traverseVals (ih : Clean M P n) (f : Val) (xs acc : List Val) (st : St) (hf : HF f)
    (hxs : AllHF xs) (hacc : AllHF acc) : CleanR HF st (traverseVals M P (n + 1) f xs acc st) := by
  cases xs with
  | nil => exact cleanR_ok rfl (.ok (.arr (fun v hv => hacc v (List.mem_reverse.mp hv))))
  | cons x xs =>
    obtain ⟨hx, hxs⟩ := allHF_cons.mp hxs
    simp only [traverseVals]
    have h1 := ih.apply f [x] st hf (allHF_cons.mpr ⟨hx, by simp [AllHF]⟩)
    generalize apply M P n f [x] st = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => (try dsimp only); exact cleanR_err h1.1
    | ok r =>
      try dsimp only
      have hr := h1.2 r rfl
      cases r with
      | err w => (try dsimp only); exact cleanR_ok h1.1 hr
      | ok w =>
        try dsimp only
        cases hr with
        | ok hw => exact cleanR_trans h1.1 (ih.traverseVals f xs (w :: acc) s1 hf hxs (allHF_cons.mpr ⟨hw, hacc⟩))
      | _ => (try dsimp only); exact cleanR_trans h1.1 (ih.traverseVals f xs (_ :: acc) s1 hf hxs (allHF_cons.mpr ⟨hr, hacc⟩))

theorem cstep_applyPrim (ih : Clean M P n) (p : Prim) (args : List Val) (st : St) (ha : AllHF args) :
    CleanR HF st (applyPrim M P (n + 1) p args st) := by
  simp only [applyPrim]
  split
  · rename_i xs f
    have hxs := arr_of_hf (ha (.arr xs) (by simp)); have hf := ha f (by simp)
    have h1 := ih.mapVals f xs st hf hxs
    generalize mapVals M P n f xs st = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => (try dsimp only); exact cleanR_err h1.1
    | ok rs => (try dsimp only); exact cleanR_ok h1.1 (.arr (h1.2 rs rfl))
  · rename_i xs f
    have hxs := arr_of_hf (ha (.arr xs) (by simp)); have hf := ha f (by simp)
    have h1 := ih.filterVals f xs st hf hxs
    generalize filterVals M P n f xs st = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => (try dsimp only); exact cleanR_err h1.1
    | ok rs => (try dsimp only); exact cleanR_ok h1.1 (.arr (h1.2 rs rfl))
  · rename_i xs init f
    exact ih.foldVals f init xs st (ha f (by simp)) (ha init (by simp)) (arr_of_hf (ha (.arr xs) (by simp)))
  · rename_i xs f; exact ih.searchVals .find f xs st (ha f (by simp)) (arr_of_hf (ha (.arr xs) (by simp)))
  · rename_i xs f; exact ih.searchVals .any f xs st (ha f (by simp)) (arr_of_hf (ha (.arr xs) (by simp)))
  · rename_i xs f; exact ih.searchVals .all f xs st (ha f (by simp)) (arr_of_hf (ha (.arr xs) (by simp)))
  · rename_i v f
    have hv := ha (.ok v) (by simp)
    cases hv with
    | ok hv => (try dsimp only); exact ih.apply f [v] st (ha f (by simp)) (by simp [AllHF, hv])
  · rename_i other _ _; exact cleanR_ok rfl (ha other (by simp))
  · rename_i v f
    have hv := ha (.ok v) (by simp)
    cases hv with
    | ok hv =>
      try dsimp only
      have h1 := ih.apply f [v] st (ha f (by simp)) (by simp [AllHF, hv])
      generalize apply M P n f [v] st = A at h1 ⊢
      obtain ⟨r1, s1⟩ := A
      cases r1 with
      | ok r => (try dsimp only); exact cleanR_ok h1.1 (.ok (h1.2 r rfl))
      | error e => (try dsimp only); exact cleanR_err h1.1
  · rename_i other _ _; exact cleanR_ok rfl (ha other (by simp))
  · rename_i xs f
    exact ih.traverseVals f xs [] st (ha f (by simp)) (arr_of_hf (ha (.arr xs) (by simp))) (by simp [AllHF])
  all_goals first
    | exact cleanR_err rfl
    | (cases hq : prim1 M p args with
       | error e => (try dsimp only); exact cleanR_err rfl
       | ok v => (try dsimp only); exact cleanR_ok rfl (prim1_hf ha hq))
theorem cstep_evalList (ih : Clean M P n) (env : Env) (st : St) (es : List Expr) (henv : HFEnv env)
    (hes : Expr.noEffL es = true) : CleanR AllHF st (evalList M P (n + 1) env st es) := by
  cases es with
  | nil => exact cleanR_ok rfl (by simp [AllHF])
  | cons e es =>
    simp only [Expr.noEffL, Bool.and_eq_true] at hes
    simp only [evalList]
    have h1 := cleanR_restore (st' := st) (ih.eval env st false e henv hes.1)
    generalize restoreDepth st (eval M P n env st false e) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => exact cleanR_err h1.1
    | ok v =>
      (try dsimp only)
      have h2 := ih.evalList env s1 es henv hes.2
      generalize evalList M P n env s1 es = B at h2 ⊢
      obtain ⟨r2, s2⟩ := B
      cases r2 with
      | error e => exact cleanR_err (h2.1.trans h1.1)
      | ok vs => exact cleanR_ok (h2.1.trans h1.1) (allHF_cons.mpr ⟨h1.2 v rfl, h2.2 vs rfl⟩)

theorem hfEnv_bind (nm : Option String) {w : Val} {vars : Env} (hw : HF w) (hvars : HFEnv vars) :
    HFEnv (match nm with | some x => (x, w) :: vars | none => vars) := by
  cases nm with
  | none => exact hvars
  | some x =>
    intro kv hkv; simp only [List.mem_cons] at hkv
    rcases hkv with rfl | h
    · exact hw
    · exact hvars kv h

theorem cstep_evalDo (ih : Clean M P n) (env vars : Env) (st : St) (bs : List (Option String × Expr))
    (henv : HFEnv env) (hvars : HFEnv vars) (hbs : Expr.noEffBinds bs = true) :
    CleanR (fun r => match r with | .inl v => HF v | .inr vs => HFEnv vs) st (evalDo M P (n + 1) env vars st bs) := by
  cases bs with
  | nil => exact cleanR_ok rfl hvars
  | cons b rest =>
    obtain ⟨nm, e⟩ := b
    simp only [Expr.noEffBinds, Bool.and_eq_true] at hbs
    simp only [evalDo]
    have h1 := cleanR_restore (st' := st) (ih.eval (vars ++ env) st false e (hfEnv_append hvars henv) hbs.1)
    generalize restoreDepth st (eval M P n (vars ++ env) st false e) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => exact cleanR_err h1.1
    | ok v =>
      have hv := h1.2 v rfl
      cases v with
      | err w => (try dsimp only); exact cleanR_ok h1.1 hv
      | ok w =>
        (try dsimp only)
        cases hv with
        | ok hw => exact cleanR_trans h1.1 (ih.evalDo env _ s1 rest henv (hfEnv_bind nm hw hvars) hbs.2)
      | _ => (try dsimp only); exact cleanR_trans h1.1 (ih.evalDo env _ s1 rest henv (hfEnv_bind nm hv hvars) hbs.2)

theorem cstep_eval (ih : Clean M P n) (hP : ProgNoEff P) (env : Env) (st : St) (entered : Bool) (e : Expr)
    (henv : HFEnv env) (he : e.noEff = true) : CleanR HF st (eval M P (n + 1) env st entered e) := by
  cases e with
  | lit l => simp only [eval]; exact cleanR_ok rfl (lit_hf l)
  | var x =>
    simp only [eval]
    cases hx : lookupVar P env x with
    | some v => exact cleanR_ok rfl (lookupVar_hf hP henv hx)
    | none => exact cleanR_err rfl
  | prim p => simp only [eval]; exact cleanR_ok rfl (.prim p)
  | lam ps ret body pure =>
    simp only [Expr.noEff] at he
    simp only [eval]; exact cleanR_ok rfl (.clo henv he)
  | app f args =>
    simp only [Expr.noEff, Bool.and_eq_true] at he
    simp only [eval]
    have h1 := cleanR_restore (st' := st) (ih.eval env st false f henv he.1)
    generalize restoreDepth st (eval M P n env st false f) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => exact cleanR_err h1.1
    | ok fv =>
      (try dsimp only)
      have h2 := ih.evalList env s1 args henv he.2
      generalize evalList M P n env s1 args = B at h2 ⊢
      obtain ⟨r2, s2⟩ := B
      cases r2 with
      | error e => exact cleanR_err (h2.1.trans h1.1)
      | ok argv =>
        (try dsimp only)
        have hfv := h1.2 fv rfl
        have hargs := h2.2 argv rfl
        cases hfv with
        | clo hce hb =>
          (try dsimp only)
          split
          · exact cleanR_err (h2.1.trans h1.1)
          · split
            · exact cleanR_err (h2.1.trans h1.1)
            · rename_i cenv ps body name _ _
              apply cleanR_trans (s1 := s2) (h2.1.trans h1.1)
              apply cleanR_trans (s1 := if (name.isSome && !entered) = true then { s2 with depth := s2.depth + 1 } else s2)
              · split <;> rfl
              · exact ih.eval _ _ _ _ (hfEnv_append (hfEnv_bindParams hargs) hce) hb
        | _ => (try dsimp only); exact cleanR_trans (h2.1.trans h1.1) (ih.apply _ argv s2 (by constructor <;> assumption) hargs)
  | let_ x rhs body =>
    simp only [Expr.noEff, Bool.and_eq_true] at he
    simp only [eval]
    have h1 := cleanR_restore (st' := st) (ih.eval env st false rhs henv he.1)
    generalize restoreDepth st (eval M P n env st false rhs) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => exact cleanR_err h1.1
    | ok v =>
      (try dsimp only)
      have henv' : HFEnv ((x, v) :: env) := by
        intro kv hkv; simp only [List.mem_cons] at hkv
        rcases hkv with rfl | h
        · exact h1.2 v rfl
        · exact henv kv h
      exact cleanR_trans h1.1 (ih.eval _ s1 entered body henv' he.2)
  | ite c th el =>
    simp only [Expr.noEff, Bool.and_eq_true] at he
    simp only [eval]
    have h1 := cleanR_restore (st' := st) (ih.eval env st false c henv he.1.1)
    generalize restoreDepth st (eval M P n env st false c) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => exact cleanR_err h1.1
    | ok v =>
      cases v with
      | bool b =>
        cases b
        · (try dsimp only); exact cleanR_trans h1.1 (ih.eval env s1 entered el henv he.2)
        · (try dsimp only); exact cleanR_trans h1.1 (ih.eval env s1 entered th henv he.1.2)
      | _ => (try dsimp only); exact cleanR_err h1.1
  | match_ sc arms =>
    simp only [Expr.noEff, Bool.and_eq_true] at he
    simp only [eval]
    have h1 := cleanR_restore (st' := st) (ih.eval env st false sc henv he.1)
    generalize restoreDepth st (eval M P n env st false sc) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => exact cleanR_err h1.1
    | ok sv =>
      (try dsimp only)
      cases hfa : findArm M arms sv with
      | none => exact cleanR_err h1.1
      | some pr =>
        obtain ⟨body, bs⟩ := pr
        obtain ⟨hbs, hb⟩ := findArm_hf (h1.2 sv rfl) he.2 hfa
        exact cleanR_trans h1.1 (ih.eval _ s1 entered body (hfEnv_append hbs henv) hb)
  | obj fs =>
    simp only [Expr.noEff] at he
    simp only [eval]
    have h1 := ih.evalList env st (fs.map Prod.snd) henv (noEffFields_map he)
    generalize evalList M P n env st (fs.map Prod.snd) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => exact cleanR_err h1.1
    | ok vs =>
      (try dsimp only)
      exact cleanR_ok h1.1 (objOf_hf (fun kv hkv => by
        obtain ⟨k, v⟩ := kv
        exact h1.2 vs rfl v (List.of_mem_zip hkv).2))
  | field o name =>
    simp only [Expr.noEff] at he
    simp only [eval]
    have h1 := cleanR_restore (st' := st) (ih.eval env st false o henv he)
    generalize restoreDepth st (eval M P n env st false o) = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => exact cleanR_err h1.1
    | ok v =>
      have hv := h1.2 v rfl
      cases hv with
      | obj hfs =>
        (try dsimp only)
        rename_i fs
        cases hg : assocGet fs name with
        | none => exact cleanR_err h1.1
        | some w => exact cleanR_ok h1.1 (hfs (name, w) (hf_assocGet hg))
      | _ => (try dsimp only); exact cleanR_err h1.1
  | effectCall h eff args => simp [Expr.noEff] at he
  | do_ binds body =>
    simp only [Expr.noEff, Bool.and_eq_true] at he
    simp only [eval]
    have h1 := ih.evalDo env [] st binds henv (by simp [HFEnv]) he.1
    generalize evalDo M P n env [] st binds = A at h1 ⊢
    obtain ⟨r1, s1⟩ := A
    cases r1 with
    | error e => exact cleanR_err h1.1
    | ok r =>
      have hr := h1.2 r rfl
      cases r with
      | inl v => (try dsimp only); exact cleanR_ok h1.1 hr
      | inr vars => (try dsimp only); exact cleanR_trans h1.1 (ih.eval _ s1 entered body (hfEnv_append hr henv) he.2)

theorem clean_succ (ih : Clean M P n) (hP : ProgNoEff P) : Clean M P (n + 1) where
  eval := fun env st entered e henv he => cstep_eval ih hP env st entered e henv he
  evalList := fun env st es henv hes => cstep_evalList ih env st es henv hes
  evalDo := fun env vars st bs henv hvars hbs => cstep_evalDo ih env vars st bs henv hvars hbs
  apply := fun f args st hf ha => cstep_apply ih f args st hf ha
  applyPrim := fun p args st ha => cstep_applyPrim ih p args st ha
  mapVals := fun f xs st hf hxs => cstep_mapVals ih f xs st hf hxs
  filterVals := fun f xs st hf hxs => cstep_filterVals ih f xs st hf hxs
  foldVals := fun f acc xs st hf hacc hxs => cstep_foldVals ih f acc xs st hf hacc hxs
  searchVals := fun k f xs st hf hxs => cstep_searchVals ih k f xs st hf hxs
  traverseVals := fun f xs acc st hf hxs hacc => cstep_traverseVals ih f xs acc st hf hxs hacc

theorem clean (hP : ProgNoEff P) : ∀ n, Clean M P n
  | 0 => clean_zero M P
  | n + 1 => clean_succ (clean hP n) hP

/-- 純粋な関数はエフェクトを起こさない（ステージ5の主定理）。EffectCall のない式とプログラムを、
    host の関数値を含まない環境で評価すると、どの燃料・どの Model でも host 呼び出しの記録は増えず、
    結果の値も host の関数値を含まない。 -/
theorem pure_no_effect (hP : ProgNoEff P) {env : Env} (henv : HFEnv env) {e : Expr} (he : e.noEff = true)
    (n : Nat) (st : St) (entered : Bool) :
    (eval M P n env st entered e).2.log = st.log ∧ ∀ v, (eval M P n env st entered e).1 = .ok v → HF v :=
  (clean hP n).eval env st entered e henv he

end

end UmeLisp
