import UmeLisp.Syntax.Core
/-!
# 値（仕様 §8.2）

Scala 実装 `lists.ast.Value` に対応する。

- `num` は IEEE 754 倍精度（Lean の `Float`）。
- `dec` はスケール済み整数（SCALE=18、範囲は i128、§11.2）。範囲は演算側で検査する。
- `obj` は (名前, 値) の連想リスト。実装は TreeMap（キーは一意・ソート済み）。
- `clo` は閉包。`name = some f` は `defn` 由来で、呼び出し深さに数える（§8.5）。
- `prim` は組み込み関数値（実装 `Value.Builtin`）。
- `hostFn` はモック host のハンドラ（実装 `Value.HostMock`）。呼ぶと `default` を返し、呼び出しを記録する。
-/
namespace UmeLisp

inductive Val where
  | num (x : Float)
  | dec (x : Int)
  | str (s : String)
  | bool (b : Bool)
  | nil
  | arr (items : List Val)
  | obj (fields : List (String × Val))
  | ok (v : Val)
  | err (v : Val)
  | clo (env : List (String × Val)) (params : List (String × Ty)) (body : Expr) (name : Option String)
  | prim (p : Prim)
  | hostFn (eff : String) (default : Val)
  deriving Inhabited

namespace Lit
def toVal : Lit → Val
  | .num x => .num x
  | .dec x => .dec x
  | .str s => .str s
  | .bool b => .bool b
  | .nil => .nil
end Lit

end UmeLisp
