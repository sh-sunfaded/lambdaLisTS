# lambdaLisTS

[English](README.md) | 日本語

λ LisTS（仕様: [docs/spec-v0.3.md](docs/spec-v0.3.md)、P0 + P1）の Scala 3 (JVM) 実装です。
字句解析・パーサ・脱糖 (Core IR)・双方向型検査・網羅性検査・エフェクト/モジュール検査・インタプリタ・JS バックエンド・フォーマッタ・REPL を含みます。

## 構成

| プロジェクト | 内容 |
|---|---|
| `lists-core` | ライブラリ（`lexer` → `parser` → `desugar` → `typeck`（網羅性検査含む）→ `effect` / `module` → `eval` / `backend`（JS・mock）、`fmt`、`repl`、`diag`） |
| `lists-cli` | CLI / REPL（I/O のみ。処理ロジックは core） |

`tests/fixtures` と `tests/golden` はテスト用のソースと期待出力です。

## 動作環境

- JDK 21 以上、sbt 2.x（Scala 3.9.0）
- 生成 JS の実行（とそのテスト）に Node.js

## ビルドとテスト

```bash
sbt test
```

```bash
SBT=sbt bash scripts/lists-smoke-scala.sh
```

`sbt test` は core + cli の ScalaTest / ScalaCheck（golden 比較、インタプリタと生成 JS の差分テストを含む）、スモークスクリプトは CLI の 26 件（`SMOKE: 26/26`）です。

## 使い方

サブコマンドは `check` / `compile` / `run` / `fmt` / `repl` です。深い再帰のため JVM は `-Xss512m` で動かします（`sbt run` では設定済み）。直接起動する場合は `java -Xss512m -cp <クラスパス> lists.cli.Main ...`。

```bash
sbt "cli/run compile tests/fixtures/money.lts tests/fixtures/cart.lts --out out"
sbt "cli/run run --backend mock tests/fixtures/fact.lts"
sbt "cli/run run --backend js tests/fixtures/fact.lts"
sbt "cli/run fmt tests/fixtures/money.lts"
sbt "cli/run repl --host mock --seed 42"
```

### compile — 検査 + バックエンド出力（§10.5）

`compile <files…> [--out dir] [--backend js|mock] [--seed N]`

- 診断は `Diagnostic[]` の JSON を stdout に 1 行で出力します（エラーなしは `[]`）。終了コードは 0（エラーなし）/ 1（エラーあり）/ 2（引数不正：未知の `--backend`、不正な `--seed`）。
- ファイルごとに `<file>.js` と `<file>.js.map`（source map v3）、および `runtime.js` を出力します。生成 JS は Node でそのまま実行できます（example を評価して結果を表示）。

```bash
node --enable-source-maps out/cart.js
```

- `--seed` は prop のシードとして生成 JS に埋め込まれます。
- `run` は import 先も含めて一時ディレクトリへ compile して実行します。`--backend mock` はインタプリタで example を評価し、`--backend js` は生成 JS を Node で実行します。

#### 診断の JSON 形式（§9）

```json
[
  {
    "kind": "type-mismatch",
    "severity": "error",
    "span": { "file": "test.lts", "start": 20, "end": 28, "line": 1, "col": 21 },
    "message": "型が一致しません: 期待 number、実際 (Result string ?2)",
    "data": { "expected": "number", "actual": "(Result string ?2)", "path": "(defn f).body" },
    "fix": { "op": "replace", "path": "(defn f).body", "template": "number" }
  }
]
```

- `kind`（kebab-case）: `parse-error`, `type-mismatch`, `unbound-symbol`, `non-exhaustive`, `redundant-arm`, `effect-violation`, `name-convention`, `module-cycle`, `import-not-found` など
- `span`: `start`/`end` は UTF-8 バイト位置、`line`/`col` は 1 始まり
- `data`: kind ごとの詳細（`expected`/`actual`、網羅性検査なら `missing` パターン、AST パスなど）
- `fix`: 自動修正パッチ。`op` は `replace` / `insert` / `delete`、`path` は §10.2 の AST パス

### fmt — 一貫フォーマット（in-place、§10.3）

`fmt <files…>`。インデントは 2 スペース、コメントは保持され、冪等です。パースエラーのあるファイルは変更せず、診断を JSON で出力して終了コード 1 を返します。

### repl — JSON Lines REPL（§10.1）

`repl [--host none|mock] [--seed N]`。stdin から 1 行 1 JSON のリクエストを受け、stdout に 1 行 1 JSON で応答します（`quit` のみ応答なしで終了）。

```json
{"id": 1, "op": "eval", "src": "(defn add (a : number) (b : number) : number (+ a b))"}
{"id": 2, "op": "test"}
{"id": 3, "op": "prop", "name": "add-money commutative", "seed": 42}
{"id": 4, "op": "reload", "file": "./tests/fixtures/cart.lts"}
{"id": 5, "op": "type-of", "src": "add"}
{"id": 6, "op": "host-log"}
{"id": 7, "op": "quit"}
```

- `eval`: 定義を追加し、定義名と型を返します（診断があれば `ok: false` と `errors`）
- `test`: ロード済みの全 `example` を評価します
- `prop`: prop を評価し、反例と縮小結果・シードを返します
- `reload`: ファイルを再読み込みします
- `type-of`: 式の型を返します
- `host-log`: `--host mock` で記録されたエフェクト呼び出しを返します

## 実装メモ

- 純粋関数型で実装しています（`var` / `null` / 例外送出なし。エラーは `Either` と `Diagnostic`）。連想コンテナは `TreeMap` のみで決定的です。乱数は自前の splitmix64 です。
- 末尾呼び出しは定数スタックで実行されます（§8.5）。
- v0.3 に含まれない拡張（char / map / set / ref / builder / bytes / letrec など）は未対応です。

## ライセンス

[LICENSE](LICENSE) を参照してください。
