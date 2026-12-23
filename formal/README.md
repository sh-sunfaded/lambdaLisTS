# UmeLisp 形式検証（Lean 4）

対象: main f417b7a、docs/spec-v0.3.md（v0.3.1）。Lean 4.37.0、core のみ（Mathlib なし）。

```
./check.sh   # lake build と sorry / admit / axiom 宣言の検出
```

## ステージ1: 定義と仕様・実装の対応

| Lean | 仕様 | Scala 実装 | 備考 |
|---|---|---|---|
| `Syntax/Type.lean` `Ty` | §6.1、§3.3 | `ast.Type` | 型変数・エイリアスなし（Q3）。文字列リテラル型 `lit`（Q7） |
| `Syntax/Core.lean` `Lit` `Pat` `Prim` `Expr` `Defn` | §2.3、§3.6、§5、§11 | `ast.Core`、`CPat`、`CoreDef.Defn` | span・`Core.Error` なし。stdlib は `Expr.prim`。`not` は仕様 §11 にない |
| `Syntax/Value.lean` `Val` | §8.2 | `ast.Value` | number は `Float`、decimal はスケール済み `Int` |
| `Semantics/Decimal.lean` | §11.2 | `util.Decimal` | add/sub/mul/div、half-away 丸め、i128 範囲、印字 |
| `Semantics/Model.lean` `Model` | §11.2、§11.6、§8.3 | `Decimal.fromNum/toNum`、`NumFmt`、`%`、参照等価 | 公理ではなく引数（Q4〜Q6 と Float の剰余） |
| `Semantics/Prim.lean` `valEq` `valPrint` ほか | §8.3、§11.3、§11.6 | `Values.structuralEqual/print`、`Interp` の補助 | |
| `Semantics/BigStep.lean` `eval` ほか | §8.1、§8.4、§8.5、§8.6、§7.5、§12.6 | `Interp.evalCore/loop/apply/applyBuiltin/matchValue` | 燃料つき。結果は値か rt / wrong / timeout（Q2）。式のネスト上限は写していない |
| `Typing/Subtype.lean` `Sub` | §6.2、§6.4 | `Unify.unify`（向きを決めて健全化） | Q1 |
| `Typing/Typing.lean` `HasType` `PatTy` `Refutes` `PrimTy` `Exhaustive` `ValTy` `ProgTy` | §6.3、§6.5、§7.4（do）、§11 | `Check.infer/check/doBinds/collectMatchArms/matchPattern`、`Stdlib` | 純粋な部分のみ（Q3）。網羅性は意味的な前提 |
| `Typing/Examples.lean` | §6.4 | ― | 反例 P1〜P3・P5 を規則が退けること、fact に型が付くこと |
| `Tests/Eval.lean` | §8 | `PipelineSpec` 相当 | `#guard` による実行確認（定理ではない） |
| `Audit.lean` | ― | ― | `#print axioms` |

## ステージ2: 純粋な部分の型安全性

| Lean | 内容 |
|---|---|
| `Safety/SubTrans.lean` | `Sub.trans`（部分型の推移律） |
| `Safety/Canon.lean` | 値の標準形 `canon` |
| `Safety/Pattern.lean` | `refutes_sound`、`patTy_sound`、`exhaustive_findArm` |
| `Safety/Inversion.lean` `Safety/Basic.lean` | 型付けの逆転補題、環境の補題 |
| `Safety/Soundness.lean` | `type_safety`、`progress`、`preservation` |

## ステージ3: 網羅性検査（§6.5）

| Lean | 仕様 | Scala 実装 | 備考 |
|---|---|---|---|
| `Exhaustive/Matrix.lean` `covered` `checkExhaustive` | §6.5 | `Exhaustive.witness/checkExhaustive` | Maranget の U(P, (_ … _)) を型の列つき行列で。燃料つき |
| `Exhaustive/Sound.lean` `checkExhaustive_sound` | §6.5 | ― | 検査が網羅と答えれば意味的な `Exhaustive` が成り立つ |
| `Tests/Exhaustive.lean` | §6.5 | `lists check` の non-exhaustive | `#guard` 21 件。Scala との差分テストの期待値 |

## ステージ4: decimal（§11.2）

| Lean | 内容 |
|---|---|
| `Props/Decimal.lean` | 丸めの性質（閉じた式・最近接・ちょうど半分は絶対値が大きい方・割り切れれば正確・単調）、結果が i128 に入ること、誤りの条件、可換・1.0d・符号の奇関数性、中間結果が i128 を超える例 |
| `scripts/DecDiff.lean` `scripts/stage4/` | Scala（`util.Decimal`・インタプリタ・JS）との差分テストの入力と手順 |

## ステージ5: エフェクト（§7、§8.4、§12.6）

| Lean | 内容 |
|---|---|
| `Effects/Pure.lean` `pure_no_effect` | EffectCall のない式とプログラムを、host の関数値を含まない環境で評価すると host 呼び出しの記録は増えない |
| `Effects/Host.lean` | host 呼び出しの意味（`apply_hostFn`、`effectCall_eval`）、do の早期リターン（`do_err_short`、`do_ok_bind`）、前提を外すと純粋な式が host を呼べる例（`effect_leak`） |
| `scripts/stage5/` | 実装に対する確認用の .ume と JS ドライバ |

## ステージ6: 末尾呼び出しと呼び出し深さ（§8.5）

| Lean | 内容 |
|---|---|
| `Props/TailCall.lean` | 末尾再帰は任意の長さで深さが増えない（`loop_constant_depth`）、非末尾再帰は開始時の深さ + 長さが上限を超えるときに限り depth-exceeded（`deep_ok`、`deep_exceeded`） |
| `Tests/Depth.lean` | 実装との差分テストに使った形をモデルで評価 |
| `scripts/stage6/` | インタプリタと JS の上限付近の差分テスト |

## ステージ7: Lean の意味論と Scala 実装の対応（差分テスト）

証明ではなく差分テストです。Scala 実装の正しさを保証したとは主張しません。

- `scripts/stage7/CoreDump.scala`: Scala の Parser・Desugar が作った Core IR と、Scala インタプリタ（`Interp.evalCore`）による各 example の結果を JSON 行で出す。型検査器の結果（その example にエラーがないか）も `typed` として出す。
- `scripts/stage7/Diff.lean`: その Core IR を Lean の `Expr` / `Prog` に移し、`BigStep.run` で評価して結果を比べる。
  比較に使う `Model`（`MX`）は Scala 実装に寄せた値: `printNum` = `NumFmt.print`（指数表記なし、`-0`）、`numMod` = IEEE の剰余（整数演算で正確に求める）、`toDec` / `toNum` = 最短表記経由と最近接丸め。証明はすべて任意の `Model` について成り立つので、`MX` にもそのまま当てはまる。
- `scripts/stage7/gen.py`: ランダムなプログラムの生成器。`scripts/stage7/depth.ume`: 深さ上限の境界。
- `scripts/stage7/run.sh`: 全部を通して実行する。

結果: fixture 180 例、深さ境界 6 例、生成 6,000 例と 20,000 例で、値・エラー種別（decimal の 0 除算・オーバーフロー・深さ超過）とも全件一致。
比べていないもの: EffectCall を含む 5 例（ホストのモックなし）、v0.3 に無い機能を使う fixture 4 本（bytes・char・map・letrec。Rust 実装時代の残り）、パーサと脱糖そのもの（Scala の出力をそのまま使うため）、型検査器（Lean の型規則は宣言的で実行できない）。
