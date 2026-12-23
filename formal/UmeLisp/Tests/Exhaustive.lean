import UmeLisp.Exhaustive.Sound
/-!
# 網羅性検査の具体例（ステージ3）

`#guard` はビルド時に評価される。Scala 実装（`lists check` の missing 診断）との差分テストの
期待値も兼ねる（差分テストの結果は報告書に記載）。
-/
namespace UmeLisp

private def tyA : Ty := .obj [("tag", .lit "A"), ("x", .num)]
private def tyB : Ty := .obj [("tag", .lit "B")]
private def pObj (fs : List (String × Pat)) : Pat := .obj fs
private def sLit (s : String) : Pat := .lit (.str s)

-- E1: bool の true/false
#guard checkExhaustive .bool [.lit (.bool true), .lit (.bool false)]
-- E2: true だけでは足りない
#guard !checkExhaustive .bool [.lit (.bool true)]
-- E3: Option number を number の変数と nil で
#guard checkExhaustive (.option .num) [.lit .nil, .var "n"]
-- E4: Option number を nil だけ
#guard !checkExhaustive (.option .num) [.lit .nil]
-- E5: 判別 union を tag で
#guard checkExhaustive (.union [tyA, tyB]) [pObj [("tag", sLit "A")], pObj [("tag", sLit "B")]]
-- E6: tag "B" の場合が足りない
#guard !checkExhaustive (.union [tyA, tyB]) [pObj [("tag", sLit "A")]]
-- E7: or パターン
#guard checkExhaustive (.union [tyA, tyB]) [.or [pObj [("tag", sLit "A")], pObj [("tag", sLit "B")]]]
-- E8: obj の 2 フィールドの組み合わせ（4 通り）
#guard checkExhaustive (.obj [("a", .bool), ("b", .bool)])
  [pObj [("a", .lit (.bool true)), ("b", .lit (.bool true))], pObj [("a", .lit (.bool false))],
   pObj [("b", .lit (.bool false))]]
-- E9: 1 通り足りない
#guard !checkExhaustive (.obj [("a", .bool), ("b", .bool)])
  [pObj [("a", .lit (.bool true)), ("b", .lit (.bool true))], pObj [("a", .lit (.bool false))]]
-- E10: number はリテラルでは網羅できない
#guard !checkExhaustive .num [.lit (.num 0), .lit (.num 1)]
#guard checkExhaustive .num [.lit (.num 0), .wild]
-- E11: Array は長さで網羅できない（_ が要る）
#guard !checkExhaustive (.arr .num) [.arr [], .arr [.wild]]
#guard checkExhaustive (.arr .num) [.arr [], .wild]
-- E12: 型にないフィールドを要求する obj パターンは網羅に数えない（幅部分型で値が持つとは限らない）
#guard !checkExhaustive (.obj [("a", .bool)]) [pObj [("z", .wild)]]
-- E13: 文字列リテラル型の union
#guard checkExhaustive (.union [.lit "x", .lit "y"]) [sLit "x", sLit "y"]
#guard !checkExhaustive .str [sLit "x", sLit "y"]
-- E14: 入れ子の union
#guard checkExhaustive (.union [.union [.bool, .nil], .lit "k"])
  [.lit (.bool true), .lit (.bool false), .lit .nil, sLit "k"]
-- E15: 重複キーの obj パターン（この形式化では網羅に数えない。実装は先頭だけを見る）
#guard !checkExhaustive (.obj [("a", .bool)]) [pObj [("a", .lit (.bool true)), ("a", .lit (.bool false))],
  pObj [("a", .lit (.bool false))]]
-- E16: 空の union（値がない）
#guard checkExhaustive (.union []) []
-- E17: Result と関数は分解しない
#guard !checkExhaustive (.res .num .str) [.lit (.num 0)]
#guard checkExhaustive (.res .num .str) [.var "r"]

end UmeLisp
