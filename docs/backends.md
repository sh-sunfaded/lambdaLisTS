# バックエンド実装ガイド

バックエンドは `lists.backend.Backend` トレイトで差し替えられます。CLI は `--backend <name>` で選択し、差分テストはインタープリタと任意のバックエンドの `example` 結果を比較します。

## Backend トレイト

```scala
trait Backend:
  def name: String
  def compile(sources: Vector[SourceFile], loader: ModuleLoader, seed: Long): CompileResult
  def execute(result: CompileResult, sources: Vector[SourceFile], loader: ModuleLoader, runner: ProcessRunner): Either[String, RunOutput]
```

| メソッド | 契約 |
|---|---|
| `name` | `--backend <name>` で指定される一意な名前（例: `js`, `mock`） |
| `compile` | ソース（.ume）をコンパイルする。フロントエンド（lex → parse → desugar → check）は `Frontends.run` を使える。診断と出力ファイル（`OutFile`）を `CompileResult` で返す |
| `execute` | 成果物を実行して `RunOutput(stdout, stderr, code)` を返す。外部プロセスは `ProcessRunner` 経由 |

## 登録手順

1. `lists-core/src/main/scala/lists/backend/` に `Backend` の実装を追加する（`JsBackend` / `MockBackend` を参照）。
2. `Backends.registry` に追加する。
3. `CliSpec` の差分テスト（T8）の対象にバックエンド名を指定すれば、同じケースで比較できる。

```bash
sbt "cli/run compile foo.ume --out out --backend <name>"
sbt "cli/run run --backend <name> foo.ume"
```

## 差分テストの約束

- `execute` の stdout には、各 `example` の結果を 1 行ずつ `example <index>: ok <JSON>` の形式で出すこと。JSON の値は `Ok` / `Err` が `{ "tag": "Ok"|"Err", "value": ... }`、`nil` は `null`。
- 失敗時は終了コード != 0 または `example N: FAIL ...` を出し、stderr に理由を書くこと。

## prop のバックエンド実行とシード

- prop は JS バックエンドでも実行されます。生成 `.js` に prop 本体の関数・型ディスクリプタ・本体 Core の JSON・`$SEED`・`$PROPS` を埋め込み、末尾で `prop-runtime.js` を使って評価します。
- 乱数は splitmix64 を BigInt で実装し、インタープリタとビット一致します。同じ seed なら同じ列です。
- `runtime.js` の export は §12.5 の 3 つ（`ok` / `err` / `structuralEqual`）のみで不変です。prop 用ランタイムは別モジュール `prop-runtime.js` で、prop を含む出力のときだけ出力されます。
- シード: `compile foo.ume --seed 42` で出力に `const $SEED = 42n;` が埋め込まれます。

## 現状のバックエンド

| 名前 | compile | execute |
|---|---|---|
| `js` | `.js` + `.js.map` + `runtime.js` を出力（§12） | `node <entry>` |
| `mock` | フロントエンドのみ（ファイル出力なし） | インタープリタで example を実行して結果を返す |
