# lambdaLisTS

English | [日本語](README.ja.md)

Scala 3 (JVM) implementation of λ LisTS (specification: [docs/spec-v0.3.md](docs/spec-v0.3.md), P0 + P1).
Includes lexical analysis, parser, desugaring (Core IR), bidirectional type checking, exhaustiveness checking, effect/module checking, interpreter, JS backend, formatter, and REPL.

## Structure

| Project | Content |
|---|---|
| `lists-core` | Library (`lexer` → `parser` → `desugar` → `typeck` (including exhaustiveness checking) → `effect` / `module` → `eval` / `backend` (JS・mock), `fmt`, `repl`, `diag`) |
| `lists-cli` | CLI / REPL (I/O only. Processing logic is in core) |

`tests/fixtures` and `tests/golden` are test sources and expected outputs.

## Requirements

- JDK 21 or later, sbt 2.x (Scala 3.9.0)
- Node.js for executing generated JS (and its tests)

## Build and test

```bash
sbt test
```

```bash
SBT=sbt bash scripts/lists-smoke-scala.sh
```

`sbt test` runs core + cli ScalaTest / ScalaCheck (including golden comparisons and interpreter vs generated JS differential tests); the smoke script covers 26 CLI cases (`SMOKE: 26/26`).

## Usage

Subcommands are `check` / `compile` / `run` / `fmt` / `repl`. Due to deep recursion the JVM runs with `-Xss512m` (already configured with `sbt run`). When launching directly: `java -Xss512m -cp <classpath> lists.cli.Main ...`.

```bash
sbt "cli/run compile tests/fixtures/money.lts tests/fixtures/cart.lts --out out"
sbt "cli/run run --backend mock tests/fixtures/fact.lts"
sbt "cli/run run --backend js tests/fixtures/fact.lts"
sbt "cli/run fmt tests/fixtures/money.lts"
sbt "cli/run repl --host mock --seed 42"
```

### compile — checks + backend output (§10.5)

`compile <files…> [--out dir] [--backend js|mock] [--seed N]`

- Diagnostics are output to stdout as one-line JSON `Diagnostic[]` (`[]` when there are no errors). Exit codes: 0 (no errors) / 1 (errors) / 2 (bad arguments: unknown `--backend`, invalid `--seed`).
- Outputs `<file>.js` and `<file>.js.map` (source map v3) per file, plus `runtime.js`. The generated JS runs as-is on Node (evaluates the example and shows the result).

```bash
node --enable-source-maps out/cart.js
```

- `--seed` is embedded in the generated JS as the prop seed.
- `run` compiles including imports into a temporary directory and executes. `--backend mock` evaluates examples on the interpreter; `--backend js` runs the generated JS on Node.

#### Diagnostic JSON format (§9)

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

- `kind` (kebab-case): `parse-error`, `type-mismatch`, `unbound-symbol`, `non-exhaustive`, `redundant-arm`, `effect-violation`, `name-convention`, `module-cycle`, `import-not-found`, etc.
- `span`: `start`/`end` are UTF-8 byte positions; `line`/`col` are 1-based
- `data`: per-kind details (`expected`/`actual`, `missing` patterns for exhaustiveness checking, AST paths, etc.)
- `fix`: auto-fix patch. `op` is `replace` / `insert` / `delete`, `path` is the §10.2 AST path

### fmt — consistent formatting (in-place, §10.3)

`fmt <files…>`. Indent is 2 spaces, comments are preserved, and it is idempotent. Files with parse errors are left unchanged; diagnostics are output as JSON and exit code 1 is returned.

### repl — JSON Lines REPL (§10.1)

`repl [--host none|mock] [--seed N]`. Receives one JSON request per line from stdin and responds with one JSON per line on stdout (`quit` alone exits without a response).

```json
{"id": 1, "op": "eval", "src": "(defn add (a : number) (b : number) : number (+ a b))"}
{"id": 2, "op": "test"}
{"id": 3, "op": "prop", "name": "add-money commutative", "seed": 42}
{"id": 4, "op": "reload", "file": "./tests/fixtures/cart.lts"}
{"id": 5, "op": "type-of", "src": "add"}
{"id": 6, "op": "host-log"}
{"id": 7, "op": "quit"}
```

- `eval`: adds definitions and returns definition names and types (if there are diagnostics, `ok: false` and `errors`)
- `test`: evaluates all loaded `example`s
- `prop`: evaluates a prop and returns counterexamples, shrink results, and seed
- `reload`: reloads a file
- `type-of`: returns the type of an expression
- `host-log`: returns effect calls recorded with `--host mock`

## Implementation notes

- Implemented in a pure functional style (no `var` / `null` / throwing exceptions. Errors are `Either` and `Diagnostic`). Associative containers are `TreeMap` only, for determinism. Randomness is own splitmix64.
- Tail calls execute on a constant stack (§8.5).
- Extensions not included in v0.3 (char / map / set / ref / builder / bytes / letrec etc.) are unsupported.

## License

See [LICENSE](LICENSE).
