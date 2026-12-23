import UmeLisp.Syntax.Value
/-!
# 意味論のパラメータ

値の計算の細部のうち、ステージ1では決めずに外から与えるもの。公理ではなく構造体の引数であり、
ステージ2の型安全性はどの `Model` に対しても成り立つ形で述べる。

- `toDec`: number → decimal（§11.2。仕様は未規定の部分あり: Q4 NaN/Inf、最短表記の扱い）。`none` は decimal-overflow。
- `toNum`: decimal → number（Q5。推奨案は「最も近い double」）。
- `printNum`: number の印字（§11.6。JS の Number#toString に合わせる）。
- `numMod`: number の `mod`（実装は IEEE の剰余 `%`。Lean core の Float には剰余がない）。
- `funEq`: 関数値どうしの `=`（Q6。実装は参照等価、モデルでは未規定）。
-/
namespace UmeLisp

structure Model where
  toDec : Float → Option Int
  toNum : Int → Float
  printNum : Float → String
  numMod : Float → Float → Float
  funEq : Val → Val → Bool

/-- テスト用の素朴なモデル（値の正しさは保証しない）。 -/
def Model.naive : Model where
  toDec x := if x.isNaN || x.isInf then none else some ((Float.toInt64 (x * 1e6)).toInt * 10 ^ 12)
  toNum d := Float.ofInt d / 1e18
  printNum x := toString x
  numMod x y := x - y * (x / y).floor
  funEq _ _ := false

end UmeLisp
