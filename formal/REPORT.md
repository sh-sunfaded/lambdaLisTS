# UmeLisp 形式検証 全体報告（ステージ0〜8）

対象: main f417b7a（docs/spec-v0.3.md、v0.3.1 の変更履歴を含む）と Scala 3 実装（lists-core / lists-cli）。
証明系: Lean 4.37.0（core のみ、Mathlib なし）。ブランチ formal/lean-verification（ローカルのみ）。

## 証明について
- sorry、admit、独自の axiom はありません（`./check.sh`）。
- 主な定理 45 個の `#print axioms`（UmeLisp/Audit.lean）は、Lean 標準の propext、Classical.choice、Quot.sound のどれかに依存するか、どれにも依存しません。
- 証明はすべて燃料つきの big-step 意味論の上にあります。停止性は主張しません。
- 数値の変換・印字・mod・関数の等価は `Model` の引数です。定理は任意の `Model` について成り立ちます。

## ステージごとの結果
| ステージ | 主な定理・確認 | 見つけた問題 |
|---|---|---|
| 0 準備 | 範囲、対応表、質問 Q1〜Q7 | P1〜P4（型検査を通るのに実行時に型で落ちる） |
| 1 Core IR と意味論 | 定義一式、`p5_arm_rejected` など | P5（幅部分型と obj パターン） |
| 2 型安全性 | `type_safety`、`progress`、`preservation`、`Sub.trans`、`patTy_sound` | Scala の型検査器はこの定理を満たさない（P1〜P5） |
| 3 網羅性 | `checkExhaustive_sound`（完全性は未証明） | P6（obj パターンの重複キー） |
| 4 decimal | 丸め・範囲・0 除算の性質、`intermediate_exceeds_i128`、差分 5,960 例 | D1（JS の to-num が二重に丸める） |
| 5 効果 | `pure_no_effect`（前提つき）、`do_err_short`、`effect_leak` | E1〜E3（純粋な defn から host を呼べる） |
| 6 末尾呼び出し | `loop_constant_depth`、`deep_threshold` など | T1（JS が末尾呼び出しも数える）、T2（map 経由の再帰で JS のスタックが溢れる） |
| 7 Scala との対応 | 差分テスト 26,186 例が全件一致（証明ではない） | S7-1（mod の意味が仕様にない）、S7-2（使われない古い fixture） |

## 前提と未解決
- 型安全性は純粋な部分（EffectCall なし、単一モジュール、宣言的な型規則）だけ。defn! の本体は未証明。
- `pure_no_effect` は「環境に host 関数の値がない」を前提にする。これは仕様にも型検査器にもない（E1〜E3 の原因）。
- 網羅性検査の完全性、冗長アームの検出は未証明。
- 末尾呼び出しの定数深さは 2 つの関数についてだけ。一般の定理ではない。
- Scala 実装との対応は差分テストだけ。パーサ、脱糖、型検査器、ホスト呼び出しは比べていない。実装を保証したとは主張しない。

## 推奨する対応（優先順）
1. 型検査器の健全性: §6.4 の単一化に向きを付ける（P1〜P4）、union の分解と幅部分型（P5）。
2. obj パターンの重複キーをエラーにする（P6）。
3. 効果の漏れ: 関数型に効果を持たせる（fn!）か、host のフィールド・defn!・効果のあるラムダを値として使うことを禁じる（E1〜E3）。
4. JS バックエンド: 末尾呼び出しを深さに数えない（T1）、map などの高階関数の経路でスタックが溢れないようにする（T2）、to-num を正しく丸める（D1）。
5. 仕様の明文化: decimal の途中結果は正確で i128 は結果だけに掛かる、to-num は最も近い double、to-dec の NaN/無限大はオーバーフロー、host のフィールド呼び出しは効果（Q10）、mod の意味（S7-1）、関数の等価（Q6）。
6. 使われない fixture 4 本の整理（S7-2）。
