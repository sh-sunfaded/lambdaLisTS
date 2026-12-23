import UmeLisp.Semantics.Model
import UmeLisp.Semantics.Decimal
/-!
# 値の比較・印字と、高階でない組み込み関数の補助（§8.3、§11、§11.6）

Scala 実装 `lists.eval.Values`（structuralEqual / print）と `Interp` の補助関数に対応する。
-/
namespace UmeLisp

/-- 連想リストの検索（先頭が優先）。 -/
def assocGet {α : Type} : List (String × α) → String → Option α
  | [], _ => none
  | (k, v) :: rest, x => if k = x then some v else assocGet rest x

/-- キーを一意かつ昇順（コードポイント順）に保つ挿入。同じキーは後勝ち（実装 `Keys.mapOf`）。 -/
def assocInsert {α : Type} : List (String × α) → String × α → List (String × α)
  | [], kv => [kv]
  | (k, v) :: rest, (x, w) =>
    if x = k then (x, w) :: rest
    else if x < k then (x, w) :: (k, v) :: rest
    else (k, v) :: assocInsert rest (x, w)

def objOf {α : Type} (kvs : List (String × α)) : List (String × α) :=
  kvs.foldl assocInsert []

mutual
/-- §8.3 構造的等価。number は IEEE の比較（NaN ≠ NaN）。関数値は `Model.funEq`（Q6）。 -/
def valEq (M : Model) : Val → Val → Bool
  | .num x, .num y => x == y
  | .str x, .str y => x == y
  | .bool x, .bool y => x == y
  | .nil, .nil => true
  | .dec x, .dec y => x == y
  | .arr xs, .arr ys => valEqList M xs ys
  | .obj xs, .obj ys => xs.length == ys.length && valEqObj M xs ys
  | .ok x, .ok y => valEq M x y
  | .err x, .err y => valEq M x y
  | f@(.clo ..), g@(.clo ..) => M.funEq f g
  | .prim p, .prim q => p == q
  | f@(.hostFn ..), g@(.hostFn ..) => M.funEq f g
  | _, _ => false

def valEqList (M : Model) : List Val → List Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => valEq M x y && valEqList M xs ys
  | _, _ => false

/-- 左の各フィールドが右にあり、値が等しい（キーは一意とする）。 -/
def valEqObj (M : Model) : List (String × Val) → List (String × Val) → Bool
  | [], _ => true
  | (k, v) :: rest, ys =>
    (match assocGet ys k with
     | some w => valEq M v w
     | none => false) && valEqObj M rest ys
end

mutual
/-- §11.6 印字規約（`str` と host-log が使う）。 -/
def valPrint (M : Model) : Val → String
  | .nil => "nil"
  | .str s => s
  | .num x => M.printNum x
  | .bool b => toString b
  | .dec d => Decimal.fmt d
  | .arr xs => "[" ++ " ".intercalate (valPrintList M xs) ++ "]"
  | .ok v => "(ok " ++ valPrint M v ++ ")"
  | .err v => "(err " ++ valPrint M v ++ ")"
  | .obj fs => "{" ++ ", ".intercalate (valPrintObj M fs) ++ "}"
  | .clo .. | .prim _ | .hostFn .. => "<fn>"

def valPrintList (M : Model) : List Val → List String
  | [] => []
  | v :: vs => valPrint M v :: valPrintList M vs

def valPrintObj (M : Model) : List (String × Val) → List String
  | [] => []
  | (k, v) :: rest => (k ++ ": " ++ valPrint M v) :: valPrintObj M rest
end

/-- 実装 `sliceBounds`（str-slice・slice の添字）。 -/
def sliceBounds (len : Nat) (start stop : Float) : Nat × Nat :=
  let lenF := Float.ofNat len
  let fmax (a b : Float) : Float := if a < b then b else a
  let fmin (a b : Float) : Float := if a < b then a else b
  let s := if start.isNaN then 0.0 else if start < 0.0 then fmax (lenF + start) 0.0 else fmin start lenF
  let e := if stop.isNaN then lenF else if stop < 0.0 then fmax (lenF + stop) 0.0 else fmin stop lenF
  (s.toUInt64.toNat, (fmax e s).toUInt64.toNat)

def listSlice {α : Type} (xs : List α) (a b : Nat) : List α := (xs.drop a).take (b - a)

/-- 部分文字列の判定（コードポイント列で）。 -/
def containsSub : List Char → List Char → Bool
  | s, t => if t.isPrefixOf s then true else
    match s with
    | [] => false
    | _ :: rest => containsSub rest t

/-- 区切りが空でない split（実装 `splitLiteral`: 左から重ならずに切る）。 -/
def splitLit (sep : List Char) (h : sep ≠ []) : List Char → List Char → List (List Char)
  | [], cur => [cur.reverse]
  | c :: rest, cur =>
    if sep.isPrefixOf (c :: rest) then
      cur.reverse :: splitLit sep h ((c :: rest).drop sep.length) []
    else splitLit sep h rest (c :: cur)
termination_by s => s.length
decreasing_by
  all_goals simp_wf
  all_goals (cases sep with
    | nil => exact absurd rfl h
    | cons _ _ => simp; omega)

/-- §11.3 split。区切りが空なら各コードポイントを1要素（M19）。 -/
def splitStr (s t : String) : List String :=
  if h : t.toList = [] then s.toList.map (fun c => String.singleton c)
  else (splitLit t.toList h s.toList []).map String.ofList

end UmeLisp
