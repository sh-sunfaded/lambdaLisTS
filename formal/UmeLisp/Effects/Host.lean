import UmeLisp.Effects.Pure
/-!
# host 呼び出し・do の早期リターン・エフェクトの漏れ（ステージ5、仕様 §7、§8.4、§12.6）
-/
namespace UmeLisp

variable {M : Model} {P : Prog}

/-! ## host インターフェース（§12.6） -/

/-- host の関数値を適用すると、記録に (エフェクト名, 引数) が 1 件だけ足され、host の返す値になる。
    JS の `await host.name(args)`、インタプリタの host obj のフィールド呼び出しに対応する。 -/
theorem apply_hostFn (n : Nat) (eff : String) (d : Val) (args : List Val) (st : St) :
    apply M P (n + 1) (.hostFn eff d) args st = (.ok d, { st with log := st.log ++ [(eff, args)] }) := rfl

/-- EffectCall は host 変数の obj からエフェクト名のフィールドを引き、引数を左から右へ評価してから適用する。 -/
theorem effectCall_eval (n : Nat) {env : Env} {st s1 : St} {entered : Bool} {h eff : String} {args : List Expr}
    {fs : List (String × Val)} {handler : Val} {argv : List Val}
    (hh : lookupVar P env h = some (.obj fs)) (hf : assocGet fs eff = some handler)
    (ha : evalList M P n env st args = (.ok argv, s1)) :
    eval M P (n + 1) env st entered (.effectCall h eff args) = apply M P n handler argv s1 := by
  simp only [eval, hh, hf, ha]

/-- host の obj がない、またはそのエフェクトのフィールドがないときは型の誤り（§12.6 は型検査で拒否する）。 -/
theorem effectCall_no_host (n : Nat) {env : Env} {st : St} {entered : Bool} {h eff : String} {args : List Expr}
    (hh : lookupVar P env h = none) :
    ∃ msg, eval M P (n + 1) env st entered (.effectCall h eff args) = (.error (.wrong msg), st) := by
  simp only [eval, hh]; exact ⟨_, rfl⟩

/-! ## do の早期リターン（§8.4） -/

/-- 束縛の式が Err を返したら、残りの束縛と本体は評価せず、その Err が do の値になる。
    記録（host 呼び出し）はその式までのものだけ。 -/
theorem do_err_short (n : Nat) {env : Env} {st s1 : St} {entered : Bool} {nm : Option String} {e : Expr}
    {rest : List (Option String × Expr)} {body : Expr} {w : Val}
    (he : eval M P n env st false e = (.ok (.err w), s1)) :
    eval M P (n + 2) env st entered (.do_ ((nm, e) :: rest) body) = (.ok (.err w), { s1 with depth := st.depth }) := by
  simp only [eval, evalDo, List.nil_append, restoreDepth, he]

/-- 束縛の式が Ok なら中身を名前に束縛して続ける。 -/
theorem do_ok_bind (n : Nat) {env vars : Env} {st s1 : St} {x : String} {e : Expr}
    {rest : List (Option String × Expr)} {w : Val}
    (he : eval M P n (vars ++ env) st false e = (.ok (.ok w), s1)) :
    evalDo M P (n + 1) env vars st ((some x, e) :: rest) =
      evalDo M P n env ((x, w) :: vars) { s1 with depth := st.depth } rest := by
  simp only [evalDo, restoreDepth, he]

/-! ## エフェクトの漏れ（反例の形式化） -/

private def hostTy : Ty := .obj [("log", .fn [.str] .nil)]
private def leakExpr : Expr := .app (.field (.var "h") "log") [.lit (.str "x")]
private def leakEnv : Env := [("h", .obj [("log", .hostFn "log" .nil)])]

/-- `pure_no_effect` の前提「環境に host の関数値がない」は外せない。host の obj を受け取る純粋な式
    `(let [f h.log] (f "x"))` 相当（ここでは `(h.log "x")`）は、純粋な型付けの規則で型が付き、
    EffectCall も含まないのに、評価すると host を呼ぶ。実装でも同じことが起きる（報告書の E1）。 -/
theorem effect_leak :
    HasType [] [("h", hostTy)] leakExpr .nil ∧
    EnvTy [] leakEnv [("h", hostTy)] ∧
    leakExpr.noEff = true ∧
    (eval M [] 3 leakEnv {} false leakExpr).2.log = [("log", [.str "x"])] := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · refine .app (ps := [.str]) (.field (.var rfl) rfl) (.cons (.sub .lit (.litStr "x")) .nil)
  · refine .cons ?_ .nil
    refine .obj (fun k t ht => ?_) (fun k t w ht hw => ?_)
    · simp only [assocGet] at ht ⊢; split at ht <;> simp_all
    · simp only [assocGet] at ht hw; split at ht
      · cases ht; split at hw
        · cases hw; exact .hostFn .nil
        · simp_all
      · cases ht

end UmeLisp
