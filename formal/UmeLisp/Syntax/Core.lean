import UmeLisp.Syntax.Type
/-!
# Core IR（仕様 §5）とパターン（§3.6）

Scala 実装 `lists.ast.Core` / `CPat` / `CoreDef.Defn` に対応する。

モデル化の判断:
- `span` は持たない（意味論に影響しない）。
- `Core.Error`（パーサ回復の残骸）は持たない。型検査を通ったプログラムには現れない。
- stdlib の名前は `Expr.prim` として脱糖時に解決済みとする（実装では `Var` を環境→グローバル→stdlib の順に引く）。
  ローカル束縛が stdlib 名を隠す場合の差はステージ7の差分テストで扱う。
- `EffectCall` は実装に合わせて host を束縛した変数名を持つ（仕様 §5 には host 欄がない）。
- `Do` の捨て束縛は `none`（仕様 §5 の `name: null`。実装は `"_"`）。
-/
namespace UmeLisp

/-- リテラル（§2.3）。decimal はスケール済み整数（SCALE=18、§11.2）。 -/
inductive Lit where
  | num (x : Float)
  | dec (x : Int)
  | str (s : String)
  | bool (b : Bool)
  | nil
  deriving Repr, Inhabited

/-- パターン（§3.6）。 -/
inductive Pat where
  | wild
  | var (x : String)
  | lit (l : Lit)
  | obj (fields : List (String × Pat))
  | arr (elems : List Pat)
  | or (alts : List Pat)
  deriving Repr, Inhabited

/-- 標準ライブラリ（§11）。`not` は実装にあるが仕様 §11 の表にない。 -/
inductive Prim where
  | add | sub | mul | div | lt | gt | le | ge   -- number と decimal の両方（§11.1、§11.2）
  | eq | mod | abs | min | max | not
  | str | strConcat | strSlice | len | contains | split
  | array | nth | count | slice | push | concat
  | map | filter | foldLeft | find | any | all
  | ok | err | bind | mapResult | traverse
  | toDec | toNum
  deriving Repr, Inhabited, DecidableEq

/-- Core IR（§5）。 -/
inductive Expr where
  | lit (l : Lit)
  | var (x : String)
  | prim (p : Prim)
  /-- `Lam`。`pure = true` は `defn` 由来（§5 の不変条件）。 -/
  | lam (params : List (String × Ty)) (ret : Ty) (body : Expr) (pure : Bool)
  | app (f : Expr) (args : List Expr)
  | let_ (x : String) (rhs body : Expr)
  | ite (c t e : Expr)
  | match_ (scrut : Expr) (arms : List (Pat × Expr))
  | obj (fields : List (String × Expr))
  | field (e : Expr) (name : String)
  /-- `EffectCall`。`host` は host を束縛した変数名、`eff` はエフェクト名。 -/
  | effectCall (host eff : String) (args : List Expr)
  /-- `Do`。束縛名 `none` は捨て束縛。 -/
  | do_ (binds : List (Option String × Expr)) (body : Expr)
  deriving Repr, Inhabited

/-- トップレベル定義 `defn` / `defn!`（§3.4、`CoreDef.Defn`）。 -/
structure Defn where
  name : String
  params : List (String × Ty)
  ret : Ty
  body : Expr
  pure : Bool
  deriving Repr, Inhabited

/-- 単一モジュールのプログラム（Q3）。 -/
abbrev Prog := List Defn

end UmeLisp
