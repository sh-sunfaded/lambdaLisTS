import UmeLisp.Typing.Typing
/-!
# パターン行列による網羅性検査（ステージ3、仕様 §6.5）

Maranget（"Warnings for pattern matching", 2007）の有用性判定のうち、網羅性に使う形
`U(P, (_ … _))` を、型の列を添えた行列の上で定義する。`covered n P ts = true` は
「型の列 `ts` の形を持つどの値の列にも、P のどれかの行が合う」と主張する（`n` は燃料）。

型ごとのコンストラクタ（§6.5、実装 `Exhaustive.scala` の `memberCtors`）:
- 有限: `bool`（true / false）、`nil`、文字列リテラル型、`obj`（キー列を引数に持つ 1 つ）
- `union`: 入れ子を平らにした各メンバーの和。メンバーがすべて有限のときだけ分解する
- それ以外（number・decimal・string・Array・Result・関数）は分解せず、default 行列に進む

実装との違い（いずれも結果を保守的にする側。健全性には影響しない）:
- 空の union は「コンストラクタが 0 個の有限型」として網羅済みとする（実装は default に進む）
- obj パターンに重複キーがあると、その行を特殊化で捨てる（実装は先頭の出現だけを見る）
- 燃料が尽きたら「網羅していない」と答える
-/
namespace UmeLisp

mutual
/-- union の入れ子を平らにしたメンバー（union でなければ自身）。 -/
def flat : Ty → List Ty
  | .union ms => flatL ms
  | t => [t]
def flatL : List Ty → List Ty
  | [] => []
  | m :: ms => flat m ++ flatL ms
end

/-- 有限型のコンストラクタ。obj はキー列で表す。 -/
inductive Ctor where
  | bool (b : Bool)
  | nil
  | str (s : String)
  | obj (keys : List String)
  deriving Repr

def Ctor.arity : Ctor → Nat
  | .obj ks => ks.length
  | _ => 0

/-- obj 型の引数の型（各キーの先頭の出現の型）。 -/
def objArgs (tfs : List (String × Ty)) : List Ty :=
  (tfs.map Prod.fst).map (fun k => (assocGet tfs k).getD .nil)

/-- union でないメンバーのコンストラクタと引数の型。無限・分解しない型は none。 -/
def memberCtors : Ty → Option (List (Ctor × List Ty))
  | .bool => some [(.bool true, []), (.bool false, [])]
  | .nil => some [(.nil, [])]
  | .lit s => some [(.str s, [])]
  | .obj tfs => some [(.obj (tfs.map Prod.fst), objArgs tfs)]
  | _ => none

def ctorsL : List Ty → Option (List (Ctor × List Ty))
  | [] => some []
  | m :: ms =>
    match memberCtors m, ctorsL ms with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- 型のコンストラクタが有限ならその全体。 -/
def ctorsOf (t : Ty) : Option (List (Ctor × List Ty)) := ctorsL (flat t)

mutual
/-- 先頭の or パターンを展開する。 -/
def expandHead : Pat → List Pat
  | .or alts => expandAlts alts
  | p => [p]
def expandAlts : List Pat → List Pat
  | [] => []
  | a :: as => expandHead a ++ expandAlts as
end

def Pat.isWild : Pat → Bool
  | .wild | .var _ => true
  | _ => false

def keysUnique : List String → Bool
  | [] => true
  | k :: ks => !(ks.contains k) && keysUnique ks

/-- コンストラクタ c で特殊化したときの先頭パターンの部分パターン。合わなければ none。 -/
def spec : Ctor → Pat → Option (List Pat)
  | c, .wild => some (List.replicate c.arity .wild)
  | c, .var _ => some (List.replicate c.arity .wild)
  | .bool b, .lit (.bool b') => if b = b' then some [] else none
  | .nil, .lit .nil => some []
  | .str s, .lit (.str s') => if s = s' then some [] else none
  | .obj ks, .obj flds =>
    if keysUnique (flds.map Prod.fst) && flds.all (fun kp => ks.contains kp.1) then
      some (ks.map (fun k => (assocGet flds k).getD .wild))
    else none
  | _, _ => none

/-- 特殊化した行列 S(c, P)。 -/
def specialize (c : Ctor) (rows : List (List Pat)) : List (List Pat) :=
  rows.flatMap fun r =>
    match r with
    | [] => []
    | h :: rest => (expandHead h).filterMap fun q => (spec c q).map (· ++ rest)

/-- default 行列 D(P)。 -/
def defaultM (rows : List (List Pat)) : List (List Pat) :=
  rows.flatMap fun r =>
    match r with
    | [] => []
    | h :: rest => (expandHead h).filterMap fun q => if q.isWild then some rest else none

/-- `covered n P ts`: 型の列 ts の値はすべて P のどれかの行に合う（= ¬U(P, (_ … _))）。 -/
def covered : Nat → List (List Pat) → List Ty → Bool
  | 0, _, _ => false
  | _ + 1, rows, [] => rows.any (·.isEmpty)
  | n + 1, rows, t :: ts =>
    match ctorsOf t with
    | some cs => cs.all fun ct => covered n (specialize ct.1 rows) (ct.2 ++ ts)
    | none => covered n (defaultM rows) ts

/-- 網羅性検査の燃料。足りなければ「網羅していない」側に倒れる。 -/
def exhaustiveFuel : Nat := 1000

/-- match の網羅性検査（アーム 1 本 = 1 行の行列）。 -/
def checkExhaustive (S : Ty) (ps : List Pat) : Bool :=
  covered exhaustiveFuel (ps.map fun p => [p]) [S]

end UmeLisp
