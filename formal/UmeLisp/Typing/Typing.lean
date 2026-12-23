import UmeLisp.Typing.Subtype
import UmeLisp.Semantics.BigStep
/-!
# 型検査規則（仕様 §6.3、§6.5、§8.2。純粋な部分 = ステージ0の Q3）

宣言的な規則として書く。Scala 実装の双方向検査（`Check.infer` / `Check.check`）と単一化は
アルゴリズムであり、ここでは扱わない（対応はステージ7の差分テスト）。

- 対象: EffectCall を除く Core IR（Do と Result は含む）、単一モジュール。
  EffectCall の規則はステージ5で足す。
- stdlib の多相は `PrimTy` で、使う所ごとに型を選ぶ（明示的な具体化）。
- `Γ` は局所変数、`Σ` は `defn` のシグネチャ。変数は `Γ` を先に引く（評価器 `lookupVar` と同じ順）。
- 環境の並びは評価器に合わせ、新しい束縛を先頭に置く。
- match の網羅性は意味的な前提 `Exhaustive` として置く（Maranget の検査がこれを導くことはステージ3で示す）。
-/
namespace UmeLisp

abbrev TyEnv := List (String × Ty)

/-- リテラルの型。文字列リテラルはリテラル型（Q7）、部分型で string にも使える。 -/
def Lit.ty : Lit → Ty
  | .num _ => .num
  | .dec _ => .dec
  | .str s => .lit s
  | .bool _ => .bool
  | .nil => .nil

/-! ## 値の形（網羅性の前提に使う。閉包の中身を見ない値の型付け） -/

/-- `VShape v T`: 値 v が型 T の「形」を持つ。関数型には任意の関数値を許す。
    `ValTy`（閉包の本体まで型付けする）より広いので、`VShape` に対する網羅性は `ValTy` に対しても成り立つ。 -/
inductive VShape : Val → Ty → Prop where
  | num (x : Float) : VShape (.num x) .num
  | dec (x : Int) : VShape (.dec x) .dec
  | str (s : String) : VShape (.str s) (.lit s)
  | bool (b : Bool) : VShape (.bool b) .bool
  | nil : VShape .nil .nil
  | arr {xs : List Val} {t : Ty} : (∀ x ∈ xs, VShape x t) → VShape (.arr xs) (.arr t)
  | obj {fs : List (String × Val)} {tfs : List (String × Ty)} :
      (∀ k t, assocGet tfs k = some t → (assocGet fs k).isSome) →
      (∀ k t w, assocGet tfs k = some t → assocGet fs k = some w → VShape w t) → VShape (.obj fs) (.obj tfs)
  | ok {v : Val} {o e : Ty} : VShape v o → VShape (.ok v) (.res o e)
  | err {v : Val} {o e : Ty} : VShape v e → VShape (.err v) (.res o e)
  | clo {env ps body name} {qs : List Ty} {r : Ty} : VShape (.clo env ps body name) (.fn qs r)
  | prim {p : Prim} {qs : List Ty} {r : Ty} : VShape (.prim p) (.fn qs r)
  | hostFn {eff d} {qs : List Ty} {r : Ty} : VShape (.hostFn eff d) (.fn qs r)
  | sub {v : Val} {s t : Ty} : VShape v s → Sub s t → VShape v t

/-- match の網羅性（意味的な定義）: 型 S の形を持つどの値にも、どれかのパターンが合う。 -/
def Exhaustive (S : Ty) (ps : List Pat) : Prop :=
  ∀ (M : Model) (v : Val), VShape v S → ∃ p ∈ ps, (matchPat M p v []).isSome

/-! ## パターンの型付け -/

/-- リテラルパターンが型 T の値に合いうるか（合いえなければ `Refutes`）。 -/
def litFits : Lit → Ty → Bool
  | .num _, .num => true
  | .dec _, .dec => true
  | .str _, .str => true
  | .str s, .lit s' => s == s'
  | .bool _, .bool => true
  | .nil, .nil => true
  | l, .union ms => ms.attach.any (fun ⟨m, _⟩ => litFits l m)
  | _, _ => false

/-- obj でも union でもない型。 -/
def Ty.notObjUnion : Ty → Bool
  | .obj _ | .union _ => false
  | _ => true

/-- Array でも union でもない型。 -/
def Ty.notArrUnion : Ty → Bool
  | .arr _ | .union _ => false
  | _ => true

/-- `Refutes p T`: 型 T の形を持つどの値にも p は合わない（union のメンバーを除外するのに使う）。 -/
inductive Refutes : Pat → Ty → Prop where
  | lit {l : Lit} {t : Ty} : litFits l t = false → Refutes (.lit l) t
  | objKind {fs : List (String × Pat)} {t : Ty} : t.notObjUnion = true → Refutes (.obj fs) t
  | objField {fs : List (String × Pat)} {tfs : List (String × Ty)} {k : String} {p : Pat} {tk : Ty} :
      (k, p) ∈ fs → assocGet tfs k = some tk → Refutes p tk → Refutes (.obj fs) (.obj tfs)
  | arrKind {ps : List Pat} {t : Ty} : t.notArrUnion = true → Refutes (.arr ps) t
  | arrElem {ps : List Pat} {t : Ty} {p : Pat} : p ∈ ps → Refutes p t → Refutes (.arr ps) (.arr t)
  | or {alts : List Pat} {t : Ty} : (∀ p ∈ alts, Refutes p t) → Refutes (.or alts) t
  | union {p : Pat} {ms : List Ty} : (∀ m ∈ ms, Refutes p m) → Refutes p (.union ms)

mutual
/-- `PatTy p T Δ Δ'`: 型 T の値に p が合ったとき、束縛環境は Δ から Δ' になる
    （評価器 `matchPat` と同じく、新しい束縛を先頭に置く）。 -/
inductive PatTy : Pat → Ty → TyEnv → TyEnv → Prop where
  | wild {t Δ} : PatTy .wild t Δ Δ
  | var {x t Δ} : PatTy (.var x) t Δ ((x, t) :: Δ)
  /-- リテラルは束縛しない。型との整合は要求しない（合わなければ到達しないだけで安全性に影響しない）。 -/
  | lit {l t Δ} : PatTy (.lit l) t Δ Δ
  /-- or パターンの選択肢は変数を束縛しないものに限る（判断: 実装は合った選択肢の束縛を使う）。 -/
  | or {alts t Δ} : (∀ p ∈ alts, PatTy p t [] []) → PatTy (.or alts) t Δ Δ
  | obj {fs tfs Δ Δ'} : PatTyObj fs tfs Δ Δ' → PatTy (.obj fs) (.obj tfs) Δ Δ'
  | arr {ps t Δ Δ'} : PatTyArr ps t Δ Δ' → PatTy (.arr ps) (.arr t) Δ Δ'
  /-- union の各メンバーについて、合わないこと（`Refutes`）が示せないなら、同じ束縛で型が付く。 -/
  | union {p ms Δ Δ'} :
      (∀ m ∈ ms, ¬ Refutes p m → PatTy p m Δ Δ') → PatTy p (.union ms) Δ Δ'

inductive PatTyObj : List (String × Pat) → List (String × Ty) → TyEnv → TyEnv → Prop where
  | nil {tfs Δ} : PatTyObj [] tfs Δ Δ
  | cons {k p rest tfs tk Δ Δ₁ Δ₂} :
      assocGet tfs k = some tk → PatTy p tk Δ Δ₁ → PatTyObj rest tfs Δ₁ Δ₂ →
      PatTyObj ((k, p) :: rest) tfs Δ Δ₂

inductive PatTyArr : List Pat → Ty → TyEnv → TyEnv → Prop where
  | nil {t Δ} : PatTyArr [] t Δ Δ
  | cons {p ps t Δ Δ₁ Δ₂} : PatTy p t Δ Δ₁ → PatTyArr ps t Δ₁ Δ₂ → PatTyArr (p :: ps) t Δ Δ₂
end

/-! ## 組み込み関数の型（§11、実装 `Stdlib.schemes` を具体化したもの） -/

inductive PrimTy : Prim → Ty → Prop where
  | arithNum {p} : p ∈ [Prim.add, .sub, .mul, .div, .mod, .min, .max] → PrimTy p (.fn [.num, .num] .num)
  | cmpNum {p} : p ∈ [Prim.lt, .gt, .le, .ge] → PrimTy p (.fn [.num, .num] .bool)
  /-- decimal 同士の算術（§11.2）。実装は第1・第2引数の推論結果で切り替える。 -/
  | arithDec {p} : p ∈ [Prim.add, .sub, .mul, .div] → PrimTy p (.fn [.dec, .dec] .dec)
  | cmpDec {p} : p ∈ [Prim.lt, .gt, .le, .ge] → PrimTy p (.fn [.dec, .dec] .bool)
  | eq (t : Ty) : PrimTy .eq (.fn [t, t] .bool)
  | abs : PrimTy .abs (.fn [.num] .num)
  | not : PrimTy .not (.fn [.bool] .bool)
  | str (t : Ty) : PrimTy .str (.fn [t] .str)
  /-- str-concat は任意個の string（実装の可変長の特別扱い）。 -/
  | strConcat (n : Nat) : PrimTy .strConcat (.fn (List.replicate n .str) .str)
  | strSlice : PrimTy .strSlice (.fn [.str, .num, .num] .str)
  | len : PrimTy .len (.fn [.str] .num)
  | contains : PrimTy .contains (.fn [.str, .str] .bool)
  | split : PrimTy .split (.fn [.str, .str] (.arr .str))
  /-- array は任意個の同じ型（実装の可変長の特別扱い）。 -/
  | array (n : Nat) (t : Ty) : PrimTy .array (.fn (List.replicate n t) (.arr t))
  | nth (t : Ty) : PrimTy .nth (.fn [.arr t, .num] (Ty.option t))
  | count (t : Ty) : PrimTy .count (.fn [.arr t] .num)
  | slice (t : Ty) : PrimTy .slice (.fn [.arr t, .num, .num] (.arr t))
  | push (t : Ty) : PrimTy .push (.fn [.arr t, t] (.arr t))
  | concat (t : Ty) : PrimTy .concat (.fn [.arr t, .arr t] (.arr t))
  | map (a b : Ty) : PrimTy .map (.fn [.arr a, .fn [a] b] (.arr b))
  | filter (a : Ty) : PrimTy .filter (.fn [.arr a, .fn [a] .bool] (.arr a))
  | foldLeft (a b : Ty) : PrimTy .foldLeft (.fn [.arr a, b, .fn [b, a] b] b)
  | find (a : Ty) : PrimTy .find (.fn [.arr a, .fn [a] .bool] (Ty.option a))
  | any (a : Ty) : PrimTy .any (.fn [.arr a, .fn [a] .bool] .bool)
  | all (a : Ty) : PrimTy .all (.fn [.arr a, .fn [a] .bool] .bool)
  | ok (a e : Ty) : PrimTy .ok (.fn [a] (.res a e))
  | err (a e : Ty) : PrimTy .err (.fn [e] (.res a e))
  | bind (a b e : Ty) : PrimTy .bind (.fn [.res a e, .fn [a] (.res b e)] (.res b e))
  | mapResult (a b e : Ty) : PrimTy .mapResult (.fn [.res a e, .fn [a] b] (.res b e))
  | traverse (a b e : Ty) : PrimTy .traverse (.fn [.arr a, .fn [a] (.res b e)] (.res (.arr b) e))
  | toDec : PrimTy .toDec (.fn [.num] .dec)
  | toNum : PrimTy .toNum (.fn [.dec] .num)

/-! ## 式の型付け -/

/-- 仮引数の型環境（評価器 `bindParams` と同じく、後の引数を先頭に置く）。 -/
def paramEnv (ps : List (String × Ty)) : TyEnv := ps.reverse

mutual
/-- `HasType Σ Γ e T`（§6.3 の宣言的な形）。 -/
inductive HasType (Sig : TyEnv) : TyEnv → Expr → Ty → Prop where
  | lit {Γ l} : HasType Sig Γ (.lit l) l.ty
  | var {Γ x t} : assocGet Γ x = some t → HasType Sig Γ (.var x) t
  | global {Γ x t} : assocGet Γ x = none → assocGet Sig x = some t → HasType Sig Γ (.var x) t
  | prim {Γ p t} : PrimTy p t → HasType Sig Γ (.prim p) t
  | lam {Γ ps ret body pure} :
      HasType Sig (paramEnv ps ++ Γ) body ret →
      HasType Sig Γ (.lam ps ret body pure) (.fn (ps.map Prod.snd) ret)
  | app {Γ f args ps r} :
      HasType Sig Γ f (.fn ps r) → HasTypeList Sig Γ args ps → HasType Sig Γ (.app f args) r
  | let_ {Γ x rhs body t₁ t} :
      HasType Sig Γ rhs t₁ → HasType Sig ((x, t₁) :: Γ) body t → HasType Sig Γ (.let_ x rhs body) t
  | ite {Γ c th el t} :
      HasType Sig Γ c .bool → HasType Sig Γ th t → HasType Sig Γ el t → HasType Sig Γ (.ite c th el) t
  | match_ {Γ s arms S t} :
      HasType Sig Γ s S → HasTypeArms Sig Γ arms S t → Exhaustive S (arms.map Prod.fst) →
      HasType Sig Γ (.match_ s arms) t
  /-- obj 式。フィールド名は重複しない（実装は重複を type-syntax-error にする）。 -/
  | obj {Γ fs ts} :
      (fs.map Prod.fst).Nodup → HasTypeList Sig Γ (fs.map Prod.snd) ts →
      HasType Sig Γ (.obj fs) (.obj (objOf ((fs.map Prod.fst).zip ts)))
  | field {Γ e tfs name t} :
      HasType Sig Γ e (.obj tfs) → assocGet tfs name = some t → HasType Sig Γ (.field e name) t
  /-- union へのフィールドアクセス（Q9。実装 `fieldType` の union の場合）。全メンバーが obj で、
      そのフィールドを型 t で持つ（メンバーごとに型が違うときは、先に包摂で e の型を揃える）。 -/
  | fieldUnion {Γ e name t} {tfss : List (List (String × Ty))} :
      HasType Sig Γ e (.union (tfss.map Ty.obj)) → (∀ tfs ∈ tfss, assocGet tfs name = some t) →
      HasType Sig Γ (.field e name) t
  /-- do（§6.3、§7.4-5）。各束縛は `Result T_i E`、本体は `Result T E`。 -/
  | do_ {Γ Γ' binds body t e} :
      HasTypeDo Sig Γ binds e Γ' → HasType Sig Γ' body (.res t e) →
      HasType Sig Γ (.do_ binds body) (.res t e)
  /-- 包摂（部分型）。 -/
  | sub {Γ e s t} : HasType Sig Γ e s → Sub s t → HasType Sig Γ e t

inductive HasTypeList (Sig : TyEnv) : TyEnv → List Expr → List Ty → Prop where
  | nil {Γ} : HasTypeList Sig Γ [] []
  | cons {Γ e es t ts} : HasType Sig Γ e t → HasTypeList Sig Γ es ts → HasTypeList Sig Γ (e :: es) (t :: ts)

/-- 各アーム: パターンが S に型付き、束縛を足した環境で本体が t。 -/
inductive HasTypeArms (Sig : TyEnv) : TyEnv → List (Pat × Expr) → Ty → Ty → Prop where
  | nil {Γ S t} : HasTypeArms Sig Γ [] S t
  | cons {Γ p body rest S t Δ} :
      PatTy p S [] Δ → HasType Sig (Δ ++ Γ) body t → HasTypeArms Sig Γ rest S t →
      HasTypeArms Sig Γ ((p, body) :: rest) S t

/-- do の束縛列。最後の環境 Γ' で本体を型付けする（評価器 `evalDo` と同じく新しい束縛が先頭）。 -/
inductive HasTypeDo (Sig : TyEnv) : TyEnv → List (Option String × Expr) → Ty → TyEnv → Prop where
  | nil {Γ e} : HasTypeDo Sig Γ [] e Γ
  | some {Γ x rhs rest ti e Γ'} :
      HasType Sig Γ rhs (.res ti e) → HasTypeDo Sig ((x, ti) :: Γ) rest e Γ' →
      HasTypeDo Sig Γ ((some x, rhs) :: rest) e Γ'
  | none {Γ rhs rest ti e Γ'} :
      HasType Sig Γ rhs (.res ti e) → HasTypeDo Sig Γ rest e Γ' →
      HasTypeDo Sig Γ ((none, rhs) :: rest) e Γ'
end

/-! ## 値と環境の型付け（§8.2。保存定理で使う） -/

mutual
inductive ValTy (Sig : TyEnv) : Val → Ty → Prop where
  | num (x : Float) : ValTy Sig (.num x) .num
  | dec (x : Int) : ValTy Sig (.dec x) .dec
  | str (s : String) : ValTy Sig (.str s) (.lit s)
  | bool (b : Bool) : ValTy Sig (.bool b) .bool
  | nil : ValTy Sig .nil .nil
  | arr {xs t} : (∀ x ∈ xs, ValTy Sig x t) → ValTy Sig (.arr xs) (.arr t)
  | obj {fs tfs} :
      (∀ k t, assocGet tfs k = some t → (assocGet fs k).isSome) →
      (∀ k t w, assocGet tfs k = some t → assocGet fs k = some w → ValTy Sig w t) → ValTy Sig (.obj fs) (.obj tfs)
  | ok {v o e} : ValTy Sig v o → ValTy Sig (.ok v) (.res o e)
  | err {v o e} : ValTy Sig v e → ValTy Sig (.err v) (.res o e)
  | clo {env Γ ps body name r} :
      EnvTy Sig env Γ → HasType Sig (paramEnv ps ++ Γ) body r →
      ValTy Sig (.clo env ps body name) (.fn (ps.map Prod.snd) r)
  | prim {p t} : PrimTy p t → ValTy Sig (.prim p) t
  /-- モック host のハンドラ（純粋な部分では現れないが、値としての型を与えておく）。 -/
  | hostFn {eff d qs r} : ValTy Sig d r → ValTy Sig (.hostFn eff d) (.fn qs r)
  | sub {v s t} : ValTy Sig v s → Sub s t → ValTy Sig v t

/-- 環境の型付け（名前の並びが一致し、各値が型を持つ）。 -/
inductive EnvTy (Sig : TyEnv) : Env → TyEnv → Prop where
  | nil : EnvTy Sig [] []
  | cons {x v t env Γ} : ValTy Sig v t → EnvTy Sig env Γ → EnvTy Sig ((x, v) :: env) ((x, t) :: Γ)
end

/-- 値の列の型付け（引数列など）。 -/
inductive ValsTy (Sig : TyEnv) : List Val → List Ty → Prop where
  | nil : ValsTy Sig [] []
  | cons {v vs t ts} : ValTy Sig v t → ValsTy Sig vs ts → ValsTy Sig (v :: vs) (t :: ts)

/-! ## プログラム -/

/-- `defn` のシグネチャ。 -/
def Defn.sig (d : Defn) : String × Ty := (d.name, .fn (d.params.map Prod.snd) d.ret)

/-- 純粋な部分のプログラムの型付け: 名前は重複せず、各 `defn` は純粋で、本体が戻り値型を持つ。 -/
structure ProgTy (P : Prog) : Prop where
  nodup : (P.map Defn.name).Nodup
  pure : ∀ d ∈ P, d.pure = true
  body : ∀ d ∈ P, HasType (P.map Defn.sig) (paramEnv d.params) d.body d.ret

end UmeLisp
