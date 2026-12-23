/-!
# 型（仕様 §6.1、§3.3）

Scala 実装 `lists.ast.Type`（lists-core/src/main/scala/lists/ast/Core.scala）に対応する。

モデル化の判断（ステージ0の Q3・Q7 による）:
- 型変数 `Var` は持たない。stdlib の rank-1 多相は、使う所で型を明示的に与える（`Typing.PrimTy`）。
- 型エイリアス `Alias` は持たない（脱糖・型検査の前段で展開済みとみなす）。
- 文字列リテラル型 `lit s` を持つ（Q7。§6.5 と実装で使われている）。
- `Option T` は `union [T, nil]` の略記（§4）。
- union の正規化（重複除去・ソート、§6.2）は型の同一性ではなく部分型関係で扱う。
-/
namespace UmeLisp

inductive Ty where
  | num
  | dec
  | str
  | bool
  | nil
  /-- 文字列リテラル型（例: `(obj (tag "A"))` の `"A"`）。 -/
  | lit (s : String)
  | arr (elem : Ty)
  | union (members : List Ty)
  /-- 構造的な obj 型。フィールド名は重複しないことを `Ty.WF` で要求する。 -/
  | obj (fields : List (String × Ty))
  | res (ok err : Ty)
  | fn (params : List Ty) (ret : Ty)
  deriving Repr, Inhabited

namespace Ty

/-- `(Option T)` の糖衣（§3.3、§4）。 -/
def option (t : Ty) : Ty := .union [t, .nil]

end Ty
end UmeLisp
