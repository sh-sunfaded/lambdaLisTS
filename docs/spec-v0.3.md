# UmeLisp 言語仕様 v0.3.1 (P0 + P1)

> 2026-12-23 に λ LisTS から UmeLisp へ改名（表記のみ。言語規定に変更なし）。

Status: Normative（規範）
Version: v0.3.1 (P0 + P1 完了版)
Backend: JavaScript (ES2022, ESM)
実装言語（処理系）: Scala 3 (JVM)
最終更新: 2026-12-24

---

## 0. この仕様の位置づけ

本仕様は **v0.3.1** であり、**P0（最小実装）とP1（エフェクト・decimal・prop評価）を統合した版** である。P2以降のロードマップは §14 に記す。本仕様に反する実装は非準拠とする。

規範的な用語:

- MUST / しなければならない: 必須
- SHOULD / すべき: 推奨（正当な理由があれば逸脱可）
- MAY / してよい: 任意

### 0.1 変更履歴

| 版 | 内容 |
|---|---|
| v0.1 | 初版（P0仕様） |
| v0.2 | 再考証による修正（25件の問題を修正、4決定を反映） |
| v0.3 | P1完了に伴う版上げ。M19–M24の変更を反映（§10.1 host-log op文書化、§10.5 CLI一覧更新、Option生値表現、split("")挙動、decimal追加、defn!完全実装、prop実評価、host DI） |
| v0.3.1 | 総合検証（2026-12-23）の指摘を反映した明確化。§6.2 union 正規化は重複除去のみ、§6.5 コンストラクタの定義、§8.3 `=` は実行時の全フィールドを比べる、§8.5 呼び出し深さの数え方、§9 診断の並び順・kind 一覧・fix テンプレート、§10.1 seed は文字列・REPL エラーは Diagnostic、§10.3 空行とコメントの扱い、§10.5 `--seed` は `0x` 付き 16 進・`lists test`・`fmt --check`・終了コード、§11.1 可変長算術を削除、§11.2 decimal リテラルと範囲、§11.4 nth の小数添字は nil、§12.5 prop-runtime.js、§12.6 host 引数の検査 |

### 0.2 v0.2→v0.3 の主な変更点

1. **Option の実行時表現は生値T**（Ok/Err包みなし。型は正しく、インタプリタ側の誤りを修正）
2. **split("") はJS挙動**（各Unicodeスカラー値文字を1要素、空文字列要素なし）
3. **host DI**（M20）: ホスト能力をインターフェースとして注入。`repl --host mock`、`host-log` op追加
4. **defn! 完全実装**（M21）: エフェクト実行、do-io。束縛は`[name expr]`のみに厳格化
5. **prop 実評価**（M22）: 自前splitmix64 PRNG、`DEFAULT_SEED=0x5EED1A7C2B219D4F`、`--seed`、反例縮小、機械可読JSON出力
6. **decimal**（M23）: SCALE=18固定小数点、i128/BigIntビット一致、`1.50d`リテラル、half-away丸め
7. **§10.1**: host-log op文書化（応答形式・印字形式・決定性・既知の制約）
8. **§10.5**: CLI一覧に `--host`/`--seed` 反映

---

## 1. 設計原則

1. 構文はS式のみ。マクロなし。リーダマクロなし。
2. 純粋性は構文で分離。`defn`（純粋）と `defn!`（エフェクト）。
3. 型は双方向。関数シグネチャの注釈必須。ローカル変数のみ推論。
4. 脱出ハッチなし。`any`・キャスト・`eval` は存在しない。
5. 1つのことを1つの方法で。命名・引数順・糖衣は決定的。
6. エラーは機械可読。構造化JSON＋パッチテンプレート。
7. ASTが真実。テキストは描画。全ノードに安定span。
8. 段階的開示。P0で覚えることを最小に。

---

## 2. 字句構造

### 2.1 文字コード

ソースは UTF-8。BOMは許容するが無視する。改行は LF を MUST とする（CRLF は読み込み時に LF に正規化）。

### 2.2 トークン

```bnf
token      ::= ws | comment | paren | bracket | brace | atom
ws         ::= (' ' | '\t' | '\n' | '\r')+
comment    ::= ';' ~'\n'* '\n'?           ; 行コメント
paren      ::= '(' | ')'
bracket    ::= '[' | ']'
brace      ::= '{' | '}'                   ; 予約（パースエラー）
atom       ::= number | string | keyword | symbol | nil | bool
```

### 2.3 アトム

```bnf
number     ::= /-?[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?/ | /-?[0-9]+\.[0-9]+d/   ; decimalリテラルは末尾d
string     ::= '"' (escape | ~["\\\n])* '"'
escape     ::= '\\' ('"' | '\\' | 'n' | 't' | 'r' | 'u' hex{4})
keyword    ::= ':' symbol-name
symbol     ::= symbol-name '!'?
symbol-name::= /[a-zA-Z_][a-zA-Z0-9_\-?!]*/    ; kebab-case 強制
nil        ::= 'nil'
bool       ::= 'true' | 'false'
```

規約:

- シンボル名は **kebab-case を MUST** とする（camelCase・snake_case はコンパイルエラー `name-convention`）。検出規則: 大文字または `_` を含む定義名・param・束縛・フィールド・import-export・dotted各セグメント。
- 末尾 `!` は **エフェクト呼び出し** を表す（§7）。
- 予約語: `defn defn! fn let if match do obj type prop example import export effect nil true false`。

### 2.4 span

すべてのASTノードは `span = { file, start, end, line, col }` を持つ MUST。行・列は1始まり。

---

## 3. 構文

### 3.1 プログラム

```bnf
program ::= top-form*
top-form ::= import | export | type-def | effect-def | defn | defn! | prop | example
```

### 3.2 リストとベクタ

`( ... )` と `[ ... ]` はリーダレベルで同一のリストノード。意味は文脈（let、match、do、型構文）で決まる。`{ ... }` は予約（パース時にエラー）。

### 3.3 型構文

```bnf
type ::= 'number' | 'string' | 'bool' | 'nil' | 'decimal'
       | '(' 'Array' type ')'
       | '(' 'union' type+ ')'
       | '(' 'obj' field* ')'
       | '(' 'Result' type type ')'
       | '(' 'fn' '(' param* ')' ':' type ')'
       | '(' 'Option' type ')'                    ; (union T nil) の糖衣
       | symbol                                   ; 型エイリアス

field ::= '(' symbol type ')'
param ::= '(' symbol type ')'
```

### 3.4 定義

```bnf
type-def   ::= '(' 'type' symbol type ')'
effect-def ::= '(' 'effect' symbol ':' type ')'
defn       ::= '(' 'defn' symbol '(' param* ')' ':' type body ')'
defn!      ::= '(' 'defn!' symbol '(' param* ')' ':' type body ')'
```

規則:

- `defn` は **純粋関数**（MUST）。エフェクト呼び出しを含んではならない。
- `defn!` は **エフェクト関数**。P1で完全実装済み。
- 関数シグネチャの引数型・戻り値型は **必須**（MUST）。引数構文はフラット＋コロン: `(defn f (x : T) (y : U) : R)`。

### 3.5 式

```bnf
body ::= expr
expr ::= atom
       | symbol
       | '(' symbol expr* ')'                    ; 関数適用 or 特殊フォーム
       | '(' 'let' '[' bind* ']' expr ')'
       | '(' 'if' expr expr expr ')'
       | '(' 'match' expr arm+ ')'
       | '(' 'do' bind* expr ')'                 ; bind は [name expr] 形式のみ
       | '(' 'obj' '(' symbol expr ')'* ')'
       | '(' 'fn' '(' param* ')' ':' type expr ')'
       | '(' '->' expr expr+ ')'                  ; パイプ糖衣
       | expr '.' symbol                          ; フィールドアクセス糖衣

bind ::= '[' symbol expr ']'                     ; do の束縛は括弧ペアのみ（厳格化）
arm  ::= '[' pattern expr ']'
```

### 3.6 パターン

```bnf
pattern ::= '_'                                    ; ワイルドカード
          | symbol                                 ; 変数束縛
          | number | string | bool | nil           ; リテラル
          | decimal-literal                        ; P1追加
          | '(' 'obj' '(' symbol pattern ')'* ')'  ; オブジェクトパターン
          | '(' 'Array' pattern* ')'               ; 配列パターン
          | '(' 'or' pattern+ ')'                  ; 選択
```

### 3.7 テスト

```bnf
prop    ::= '(' 'prop' string '(' 'forall' '[' param* ']' expr ')' ')'
example ::= '(' 'example' expr '=>' expr ')'
```

- `example` は決定的テスト（P0から有効）。
- `prop` はP1で実評価対応（自前PRNG、決定性維持）。

### 3.8 モジュール

```bnf
import ::= '(' 'import' string '(' symbol* ')' ')'
export ::= '(' 'export' symbol* ')'
```

規則:

- import のパスは相対パス（`./`、`../`）またはパッケージ名。
- `*` ワイルドカード・`as` リネームは禁止（MUST）。
- export されていないシンボルは他ファイルから参照不可。

---

## 4. 脱糖（Surface → Core IR）

すべての糖衣は **決定的** に Core IR へ展開される。

| Surface | Core IR |
|---|---|
| `(let [a e1 b e2] body)` | `Let(a, e1, Let(b, e2, body))` |
| `(do [x e1] [y e2] body)` | `Do([{x,e1},{y,e2}], body)` |
| `(when c e)` | `If(c, e, Lit(nil))` |
| `(cond [c1 e1] ... [:else eN])` | `If(c1, e1, If(..., eN))` |
| `(and a b)` | `If(a, b, Lit(false))` |
| `(or a b)` | `Let($t, a, If($t, Lit(true), b))` |
| `(-> x f)` | `App(f, [x])` |
| `(-> x f g)` | `App(g, [App(f, [x])])` |
| `(obj (a e1) (b e2))` | `Obj([["a",e1],["b",e2]])` |
| `(Option T)` | `(union T nil)` |
| `o.a` | `Field(o, "a")` |

let は単一束縛に正規化（MUST）。do の bind は順序を保つ。

---

## 5. Core IR

```typescript
type Core =
  | { k: "Lit"; value: Value; span: Span }
  | { k: "Var"; name: string; span: Span }
  | { k: "Lam"; params: Param[]; ret: Type; body: Core; pure: boolean; span: Span }
  | { k: "App"; fn: Core; args: Core[]; span: Span }
  | { k: "Let"; name: string; rhs: Core; body: Core; span: Span }
  | { k: "If"; cond: Core; then: Core; else: Core; span: Span }
  | { k: "Match"; scrutinee: Core; arms: MatchArm[]; span: Span }
  | { k: "Obj"; fields: [string, Core][]; span: Span }
  | { k: "Field"; obj: Core; name: string; span: Span }
  | { k: "EffectCall"; effect: string; args: Core[]; span: Span }
  | { k: "Do"; binds: { name: string | null; expr: Core }[]; body: Core; span: Span }

type Param   = { name: string; type: Type }
type MatchArm = { pattern: Pattern; body: Core }
```

不変条件:

- `Lam.pure = true` のとき body に EffectCall を含まない（エフェクト検査が保証）。
- `Do` は **末尾位置限定**（§7.3）。式中に現れない。
- `Match.arms` は **網羅的**（型検査が保証）。

---

## 6. 型システム

### 6.1 型の表現

```typescript
type Type =
  | { k: "number" } | { k: "string" } | { k: "bool" } | { k: "nil" } | { k: "decimal" }
  | { k: "array"; element: Type }
  | { k: "union"; members: Type[] }              // 正規化済み（重複除去・ソート）
  | { k: "obj"; fields: Map<string, Type> }      // 構造的、幅部分型
  | { k: "result"; ok: Type; err: Type }
  | { k: "fn"; params: Type[]; ret: Type }
  | { k: "var"; id: number }                     // 型変数（rank-1、stdlib用）
  | { k: "alias"; name: string }                 // 展開済み
```

### 6.2 型の等価性

- **構造的等価**（MUST）。名前的等価は採用しない。
- union は正規化: 重複除去（`T | T = T`）と nil の Option 糖衣。正規表示はバイト順ソート。メンバー間の部分型の吸収（`{a,b} | {a}` を `{a}` にまとめる等）は **行わない**。
- obj は **幅部分型**: `{a, b}` は `{a}` に代入可能。

### 6.3 双方向型付け

2つのモード:

- `infer(expr) → Type`: 式から型を推論
- `check(expr, expected) → void`: 式が期待型に適合するか検査

| 式 | infer / check |
|---|---|
| リテラル | infer = リテラル型（number/string/bool/nil/decimal） |
| 変数 | infer = 環境の型 |
| Lam | シグネチャ注釈から fn 型を構築。本体を check(body, ret) |
| App | infer(fn) が fn 型であることを要求。引数を check(arg, param)。結果は ret |
| Let | infer(rhs) を環境に束縛。本体を check |
| If | check(cond, bool)。両分岐を check(e, expected)（または infer して unify） |
| Match | infer(scrutinee)。各アームのパターンを束縛。本体を check。網羅性検査 |
| Obj | フィールドの型を infer。obj 型を構築 |
| Field | infer(obj) が obj 型で、フィールドが存在することを要求 |
| Do | 各 bind の infer が Result<T, E>。name は T に束縛。E は統一。本体を check |
| EffectCall | effect 宣言のシグネチャと照合 |

### 6.4 単一化（unify）

```
unify(T, T) = ok
unify(number, number) = ok
unify(T, union(...)) = いずれかのメンバーと unify すれば ok
unify(obj1, obj2) = obj2 の全フィールドが obj1 に存在し、型が unify
unify(result(T1,E1), result(T2,E2)) = unify(T1,T2) ∧ unify(E1,E2)
unify(fn(P1)->R1, fn(P2)->R2) = 引数・戻り値を unify
```

失敗時は構造化エラーを返す（§9）。

### 6.5 網羅性検査（Maranget のアルゴリズム）

match のパターン行列に対し:

1. **網羅性**: 全ケースが覆われているか。覆われていなければ missing パターンを報告。
2. **冗長性**: 到達不能なアームを警告。

パターン行列の有用性判定（Maranget 2007）で行う。型ごとのコンストラクタは次のとおり:

- 有限: `bool`（true / false）、`nil`、文字列リテラル型（その文字列）、`obj`（フィールド列を引数に持つ 1 コンストラクタ）
- `union`: 各メンバーのコンストラクタの和。メンバーがすべて有限のときだけ完全な集合になる
- 無限: `(Array T)`（長さごと）、`number`・`decimal`・`string`（リテラルごと）
- 分解しない: `Result`・関数・型変数（変数・`_` でのみ網羅できる）

missing は貼れるパターンで報告する。値が 1 つしかない型（判別用の tag など）はその値を書き、無限な型の残りは `_` で表す（例: `(obj (tag "A"))`、`(obj (a true) (b false))`、`_`）。

---

## 7. エフェクトシステム

### 7.1 エフェクト宣言

```lisp
(effect db : (fn (op : string) (key : string) : (Option string)))
```

effect は名前付きシグネチャを登録する。`db!` の呼び出しは db のシグネチャと照合される。

### 7.2 エフェクト集合

各関数 f にエフェクト集合 eff(f) ⊆ EffectNames を割り当てる。

```
eff(defn  f) = ∅                                    （MUST、検査で強制）
eff(defn! f) = direct-effects(body(f)) ∪ ⋃_{g ∈ calls(f)} eff(g)
```

### 7.3 末尾限定制約

`Do` は以下の位置にのみ現れてよい:

- 関数本体の最上位
- let の本体
- if の then/else（両方）
- match の各アームの本体

式中に Do は現れない（MUST）。これにより生成コードが早期リターンに落ちる。

### 7.4 検査

1. `defn` の本体に EffectCall が含まれてはならない（MUST）。
2. `defn!` は `defn` を呼べる。逆は禁止。
3. EffectCall のエフェクト名は effect 宣言済みでなければならない。
4. EffectCall の引数型は宣言と一致しなければならない。
5. do の bind の式は Result<T,E> 型でなければならない（エフェクト式は除く）。束縛は `[name expr]` 形式のみ（厳格化、M21）。

### 7.5 P1での完全実装

- `defn!` の完全実装済み（M21）。JSバックエンドでは `await host.name(args)` に lowering。
- `do-io`: エフェクト式を do 内で直接実行可能。
- ホストDI（M20）: 能力インターフェースとして設計。将来のWASMホスト関数に1対1写像。

---

## 8. 意味論

### 8.1 評価戦略

- 正格評価（MUST）。引数は左から順に評価。
- if・match・and・or・cond は短絡。
- 関数適用は値呼び（call-by-value）。

### 8.2 値

```typescript
type Value =
  | number | string | boolean | null
  | decimal                                   // P1追加: { tag: "Dec", value: string }
  | Value[]
  | { [key: string]: Value }
  | { tag: "Ok"; value: Value }
  | { tag: "Err"; value: Value }
  | Closure
```

null は nil に対応。undefined は存在しない（MUST）。

### 8.3 等価性

`=` は **構造的等価**:

- プリミティブ: `===`
- decimal: SCALE=18固定小数点として値の等価
- 配列: 長さと各要素の再帰的等価
- オブジェクト: キー集合と各値の再帰的等価（ソート済みキー）。比べるのは **実行時の値が持つ全フィールド**。幅部分型（§6.2）で渡した値は余分なフィールドを保持しており、それも比較に含まれる（型上同じ `(obj (a : number))` でも `(obj (a 1) (b 2))` と `(obj (a 1))` は等しくない）
- Result: tag と value の等価
- **循環 `=` は循環検出で実行時エラー**（M16採用）

### 8.4 Result の伝播

do 内で Err が発生した場合、残りの bind と本体をスキップし、その Err を返す（早期リターン意味論）。

### 8.5 再帰

- **proper tail call は定数スタック MUST**（§8.5、M12/M13実装済み）。
  - JS: 自己再帰ループ化＋相互再帰トランポリン（SCC解析、thunk印は `Symbol("lists.tail")`）
  - インタプリタ: 末尾ループ
- 非末尾再帰の深さ上限: `MAX_CALL_DEPTH = 10000`。上限超過時はパニックせず `internal-error` を返す。
  - 深さ = 非末尾位置で活性中の `defn`/`defn!` の数。末尾呼び出しは呼び出し元の活性化を引き継ぐ。名前のない `fn` の呼び出しは数えない。両バックエンドで同じ数え方をする（MUST）。
  - JS バックエンドは各関数の入口でカウンタを増減する。CLI は node を `--stack-size=4096` で起動し、ネイティブのスタック溢れより先に上限に達するようにする。
- 末尾位置: `Lam.body` / `Let.body` / `If.then`・`else` / `Match`各アーム / `Do.body`。

### 8.6 実行時エラー定義のバックエンド中立化

実行時エラーは「JSエンジンの例外」に依存しない。各バックエンドで等価なエラーを定義する（M12判断ゲート採用）。

---

## 9. エラーモデル

### 9.1 エラーの種類

| kind | フェーズ | 内容 |
|---|---|---|
| parse-error | 字句・構文 | 括弧不足、不正トークン |
| type-mismatch | 型検査 | 型の不一致 |
| unbound-symbol | 型検査 | 未定義シンボル |
| non-exhaustive | 型検査 | 網羅性不足 |
| redundant-arm | 型検査 | 到達不能アーム（警告） |
| effect-violation | エフェクト検査 | 純粋関数からのエフェクト呼び出し |
| unknown-effect | エフェクト検査 | 未宣言エフェクト |
| arity-mismatch | 型検査 | 引数の数 |
| name-convention | 検査 | camelCase等の違反（M18実装済み） |
| duplicate-definition | 型検査 | 同じ名前の定義が 2 つ以上ある |
| type-syntax-error | 型検査 | 未定義の型名・型として読めない注釈 |
| import-not-found | モジュール | import 先のファイルがない・読めない |
| not-exported | モジュール | import した名前が相手側で export されていない |
| module-cycle | モジュール | 循環参照 |
| decimal-division-by-zero | 実行時 | decimal ゼロ除算 |
| decimal-overflow | 実行時 | decimal オーバーフロー |
| internal-error | 任意 | コンパイラのバグ |

### 9.2 エラーの構造

```typescript
type Diagnostic = {
  kind: string;
  severity: "error" | "warning";
  span: Span;
  message: string;               // 人間向け（日本語）
  data?: object;                 // 機械向け（missing、expected等）
  fix?: Patch;                   // パッチテンプレート（あれば）
};

type Patch =
  | { op: "replace"; path: string; template: string }
  | { op: "insert"; path: string; template: string }
  | { op: "delete"; path: string };
```

### 9.3 fix テンプレートの規約

- path は ASTパス（§10.2）。
- template は UmeLispソース。AIがそのまま貼れる。
- 型不一致: 式の位置では、期待型の値として型検査を通るプレースホルダ式（`0`・`""`・`false`・`nil`・`0.0d`・`(array)`・`(ok …)`・`(obj …)`・`(fn (x0 : T) : R …)`）で置換する。決められない型（型変数など）や、引数注釈など式でない位置には fix を付けない。
- 引数の数の不一致: 期待数のプレースホルダ引数を持つ呼び出し全体で置換する。
- 網羅性不足: 不足アームのテンプレート。
- エフェクト違反: フォーム全体を `defn!` 版のソースで置換する。ユーザー宣言エフェクトを直接呼び、第1引数が obj でなければ `(host : (obj …))` を先頭に足す。

診断は重複を除き、span（ファイル・開始・終了）の順に並べて返す（MUST）。
- name-convention: kebab-case変換テンプレート（MUST、M18）。

### 9.4 エラー回復

パーサは **ベストエフォート** でASTを構築する（MUST）:

- 括弧不足: 次のトップレベルフォームの直前で強制クローズ。
- 不正トークン: Error ノードとして保持し、次の区切りまで読み飛ばす。
- 1フォームの失敗は他のフォームのパースを妨げない。

---

## 10. ツール

### 10.1 REPL プロトコル（JSON Lines）

入力（1行1JSON）:

```json
{"id": 1, "op": "eval", "src": "(defn add ...)"}
{"id": 2, "op": "test"}
{"id": 3, "op": "prop", "name": "commutative"}
{"id": 4, "op": "reload", "file": "./cart.ume"}
{"id": 5, "op": "type-of", "src": "add"}
{"id": 6, "op": "host-log"}
{"id": 7, "op": "quit"}
```

出力:

```json
{"id": 1, "ok": true, "defined": "add", "type": "(fn (number number) : number)"}
{"id": 2, "ok": false, "errors": [Diagnostic, ...]}
{"id": 3, "ok": false, "counterexample": {...}, "shrunk": {...}, "seed": "0x5EED1A7C2B219D4F"}
{"id": 6, "ok": true, "host": "mock", "calls": [{"effect": "db", "args": ["5"]}]}
```

op: `eval` / `test` / `prop` / `reload` / `type-of` / `host-log` / `quit`。

- `prop` の入力は任意で `"seed": "0x…"`（§10.5 と同じ 16 進文字列）を取る。出力の `seed` は `0x` + 大文字 16 桁の文字列（JSON 数値にすると 2^53 を超える値が JS で丸まるため）。
- `type` の型表記は `(fn (引数型 …) : 戻り型)` の表示形。ソースに貼る型（§3.3）は引数に名前が要る。
- エラー応答（未知 op・不正な JSON・未知の prop を含む）の `errors` はすべて §9.2 の Diagnostic（severity・span つき）。

**host-log 応答形式**（M24文書化）:
- `host`: 注入されたホスト名。未注入時は `calls: []`。
- `calls`: 呼び出し記録の配列。各要素は `{effect: string, args: string[]}`。
- **args は印字形式（print_value文字列）で文字列化**（§11.6 REPL印字規約）。数値 `5` と文字列 `"5"` が同一記録 `"5"` になる既知の制約あり。
- 決定性: 同一セッション・同一入力なら同一応答。

### 10.2 ASTパス

ASTノードを一意に指す文字列パス:

```
(defn add-money.body.2.then)
```

- トップレベル: `(defn <name>)` または `(type <name>)` など。
- 子ノード: body、arms.<i>、then、else、binds.<i>、args.<i> など。
- 安定性: ソースの変更に対してできるだけ安定（行番号より安定）。

### 10.3 フォーマッタ

一意な出力を MUST とする。スタイルオプションは提供しない。

- インデント: 2スペース。
- 1行の最大長: なし（S式なので折り返し規則が単純）。
- リスト要素の改行: defn・match・do は各要素を改行。その他は1行。
- トリビア（コメント・空行）を保持:
  - トップレベルのフォーム間・コメント間の空行は、元が 1 行以上なら 1 行に正規化して残す。フォーム内の空行は残さない。
  - コメントは直後の要素の前に、その要素と同じ字下げで 1 行ずつ置く。閉じ括弧・`:`・`=>` の直前のコメントはその後ろの要素へ移る。
  - 整形でコメントが失われる場合は整形せず、原文を返す（`internal-error`）。
- 複数行になったリストは要素を 1 行ずつ字下げし、閉じ括弧は最後の要素の行に付ける。
- 冪等（MUST）: 整形後の再整形で変化しない。

### 10.4 ソースマップ

JSバックエンドは **ソースマップ v3** を出力し MUST、以下を保証する:

- 実行時エラーのスタックトレースが .ume の行・列を指す。
- `(defn ...)` の関数呼び出しスタックが元の関数名を表示する。

### 10.5 CLI 一覧

```
lists compile <file.ume> [--backend js] [--out <dir>] [--seed <hex>]
lists fmt <file.ume> [--check]
lists repl [--host mock] [--seed <hex>]
lists test <file.ume> [--seed <hex>]
lists check <file.ume>
lists run [--backend js] <file.ume>
```

- `--backend`: バックエンド指定（デフォルト `js`）。未指定時は環境変数 `LISTS_BACKEND`、それもなければ `js`。
- `--host`: ホスト注入（`mock` 等）。未指定時は `calls: []`。
- `--seed`: prop評価用シード。表記は `0x` に続く 1〜16 桁の 16 進数のみ（大小文字不問）。10 進や接頭辞なしは exit 2。デフォルト `DEFAULT_SEED=0x5EED1A7C2B219D4F`。
- `test`: example と全 prop をインタプリタで評価し、REPL の `test`・`prop` と同じ応答を 1 行 1 JSON で出す。
- `fmt --check`: ファイルを書き換えず、`{"diagnostics": [...], "unformatted": [ファイル…]}` を出す。
- `check`: 診断だけを出す。`run`: コンパイルして example を実行する（差分テスト用）。
- 終了コード: 0 = 成功（警告だけなら成功）、1 = エラー診断あり・test 失敗・fmt --check で未整形あり、2 = 引数の誤り。

---

## 11. 標準ライブラリ

### 11.1 数値

| 名前 | 型 |
|---|---|
| `+ - * /` | `(fn (number number) number)`（2 引数のみ。可変長は §1 原則5「1つのことを1つの方法で」に反するため採らない） |
| `< > <= >=` | `(fn (number number) bool)` |
| `=` | `(fn (T T) bool)` 構造的等価 |
| `mod` | `(fn (number number) number)` |
| `abs min max` | 数値 |

### 11.2 decimal（P1追加）

| 名前 | 型 |
|---|---|
| `to-dec` | `(fn (number) decimal)` |
| `to-num` | `(fn (decimal) number)` |
| decimalリテラル | `1.50d` 形式（`/-?[0-9]+\.[0-9]+d/`）。小数部は 1〜18 桁。`1d`・指数つき・19 桁以上は parse-error（黙って丸めない） |
| 演算 | `+ - * /` は decimal にも対応。half-away丸め |

- i128/BigIntビット一致を保証。値の範囲はスケール済み整数で i128 全域（-2^127 〜 2^127-1）。範囲外は `decimal-overflow`。
- SCALE桁印字。
- エラー: `decimal-division-by-zero` / `decimal-overflow`。

### 11.3 文字列

| 名前 | 型 | 備考 |
|---|---|---|
| `str` | `(fn (T) string)` | 印字規約に従う |
| `str-concat` | `(fn (string ...) string)` | 旧 `concat` より改名 |
| `len` | `(fn (string) number)` | コードポイント単位 |
| `str-slice` | `(fn (string number number) string)` | UTF-16単位ではなくコードポイント単位 |
| `contains?` | `(fn (string string) bool)` | |
| `split` | `(fn (string string) (Array string))` | `split("")` は各Unicodeスカラー値文字を1要素、空文字列要素なし（JS挙動、M19） |

### 11.4 配列

| 名前 | 型 |
|---|---|
| `array` | `(fn (T ...) (Array T))` |
| `nth` | `(fn ((Array T) number) (Option T))` | 小数添字・負・範囲外・NaN は nil |
| `count` | `(fn ((Array T)) number)` | |
| `slice` | `(fn ((Array T) number number) (Array T))` | |
| `push` | `(fn ((Array T) T) (Array T))` | 不変 |
| `concat` | `(fn ((Array T) (Array T)) (Array T))` | |
| `map` | `(fn ((Array T) (fn (T) U)) (Array U))` | |
| `filter` | `(fn ((Array T) (fn (T) bool)) (Array T))` | |
| `fold-left` | `(fn ((Array T) U (fn (U T) U)) U)` | |
| `find` | `(fn ((Array T) (fn (T) bool)) (Option T))` | |
| `any? all?` | `(fn ((Array T) (fn (T) bool)) bool)` | |

### 11.5 Result

| 名前 | 型 |
|---|---|
| `ok` | `(fn (T) (Result T E))` |
| `err` | `(fn (E) (Result T E))` |
| `bind` | `(fn ((Result T E) (fn (T) (Result U E))) (Result U E))` |
| `map-result` | `(fn ((Result T E) (fn (T) U)) (Result U E))` |
| `traverse` | `(fn ((Array T) (fn (T) (Result U E))) (Result (Array U) E))` |

### 11.6 オブジェクト・印字規約

- `obj` 特殊フォーム、`field` 関数。`o.a` 糖衣あり。
- REPL印字規約（`print_value`）:
  - example行は `JSON.stringify`
  - decimalモジュールは `$json`、`Dec` は `{"tag":"Dec","value":"..."}`
  - 文字列は引用符つき、objはソート済みキー
  - host-log の args はこの印字形式で文字列化

---

## 12. JavaScript バックエンド

### 12.1 出力形式

- ESM（.mjs または "type": "module" の .js）。
- 1 .ume → 1 .js + 1 .js.map。
- 依存関係は相対 import にそのまま写像。

### 12.2 型消去

型注釈・type 定義・effect 宣言はすべて消去（MUST）。ランタイムには現れない。

### 12.3 シンボル名

kebab-case を snake_case に変換（MUST）。予約語衝突は `$` プレフィックスで回避。

### 12.4 Core IR の lowering

| Core | JS |
|---|---|
| Lit | リテラル |
| Var | 変数参照 |
| Lam | function（または const f = (...) =>） |
| App | 関数呼び出し |
| Let | `const name = ...;` |
| If | if ... else |
| Match | switch（tag 分解）or if 連鎖。スクルティニーは一度だけ評価 |
| Obj | `{ field: value }` |
| Field | `obj.name` |
| Do | 早期リターン（`if (r.tag === "Err") return r;`） |
| EffectCall | `await host.name(args)` |

### 12.5 runtime.js

3つのexportのみ（MUST）:

```javascript
export const ok  = (value) => ({ tag: "Ok",  value });
export const err = (value) => ({ tag: "Err", value });
export function structuralEqual(a, b) { /* 再帰的等価、循環検出付き */ }
```

bind・map-result・traverse は生成コードにインライン展開（runtimeに置かない）。

prop を含むモジュールは別ファイル `prop-runtime.js`（`runProps` を export）も出力する。runtime.js の 3 export の制約は prop-runtime.js には及ばない。

### 12.6 ホストインターフェース

```javascript
// 利用側が注入
const host = {
  db:  async (op, key) => ...,
  log: async (s) => ...,
};
```

グローバル注入は禁止（MUST）。`defn!` の第一引数として明示的に渡す、または REPL の `--host` で注入。

ユーザー宣言エフェクトを呼ぶ `defn!` は、引数がなければ、または第1引数が obj 型でなければ `effect-violation`（型検査で拒否する）。

### 12.7 バックエンド抽象（M13実装済み）

`Backend` トレイト: `name` / `compile` / `run`。`compile --backend`（デフォルト `js`）。テストは環境変数 `LISTS_BACKEND`。モックバックエンドで拡張性立証済み（t11）。

---

## 13. 受入テスト（P0+P1完了条件）

### P0 テスト（T1–T10）

- **T1**: 純粋関数とResult — add-money が型検査を通り、JS出力が期待値を返す。
- **T2**: 網羅性検査 — OutOfStock ケース欠如で non-exhaustive エラーと fix テンプレート。
- **T3**: do の早期リターン — check-non-empty が Err を返すと total が呼ばれずに Err が返る。
- **T4**: prop の反例（P1へ移動、実評価対応）
- **T5**: モジュール — money.ume を cart.ume が import。循環参照はエラー。
- **T6**: パーサ回復 — 括弧不足の broken と正常な ok が混在するファイルで ok は定義され、broken にのみエラー。
- **T7**: エフェクト違反 — `defn pure-run` 内の `log!` 呼び出しが effect-violation エラーとパッチを返す。
- **T8**: 差分一致 — T1–T7 すべてで、インタープリタと JS バックエンドの出力が構造的に一致。
- **T9**: source map — JS実行時エラーのスタックトレースが .ume の該当行を指す。
- **T10**: REPL JSON — eval / test / prop / type-of / host-log のJSON入出力が仕様通りに動作。深い再帰の差分一致も含む。

### P1 テスト（追加）

- Option生値表現、split("")挙動
- defn!・do-io・hostリテラルexample
- `repl --host mock` + host-log
- prop（真・偽・決定性・DEFAULT_SEED定数・--seed継承・decimalパラメータ）
- decimal（期待値・混在type-mismatch・0除算）
- name-convention検出（defn!含む）
- fmt冪等（effect/decimalリテラル）
- 後方互換（money.ume）

### 実用スモーク

- P0スモーク: 20/20達成済み（lists-smoke.sh）
- P1スモーク: 26/26達成済み（lists-p1-smoke.sh）

---

## 14. ロードマップ（P2以降、非規範的）

| フェーズ | 追加機能 | 変更点 |
|---|---|---|
| P2 | condition system（制限付き）、restart-case、handle、`!throws` コールバック方式、REPLデバッガ | |
| P3 | 増分コンパイル、LSP、ジェネリクス本格化、FFI標準 | 関数単位キャッシュ |
| P4 | WASMバックエンド（GC + Stack Switching）、完全なリスタート | サンドボックス、決定性 |
| P5 | ネイティブAOT（WASM経由）、C系バックエンド（需要次第）、i64/i53数値 | 性能 |

---

## 15. 非目標（明示的に含まない）

- マクロ、リーダマクロ
- eval、実行時コード生成
- クラス、継承、this
- 暗黙の型変換
- デフォルト引数、オーバーロード
- any、キャスト、脱出ハッチ
- イメージベース配備
- 動的型付け
- 循環モジュール依存
- グローバル状態（ホストDIで代替）

---

## 16. バージョニング

- 本仕様は **v0.3.1 (P0+P1)**。
- 破壊的変更はメジャーバージョンアップ。
- 各フェーズ完了時に仕様の該当節を更新する。

---

## 付録A. 完全な例

```lisp
;; money.ume
(type Money (obj (amount : number) (currency : string)))

(export add-money zero)

(defn zero () : Money
  (obj (amount 0) (currency "JPY")))

(defn add-money (a : Money) (b : Money) : (Result Money string)
  (if (= a.currency b.currency)
    (ok (obj (amount (+ a.amount b.amount)) (currency a.currency)))
    (err (str-concat "currency mismatch: " a.currency " vs " b.currency))))

(prop "add-money commutative"
  (forall [(a : number) (b : number)]
    (= (add-money (obj (amount a) (currency "JPY"))
                  (obj (amount b) (currency "JPY")))
       (add-money (obj (amount b) (currency "JPY"))
                  (obj (amount a) (currency "JPY"))))))
```

```lisp
;; cart.ume
(import "./money.ume" (Money add-money zero))

(type CartItem
  (obj (id : string) (price : Money) (qty : number)))

(type OrderError
  (union
    (obj (tag "EmptyCart"))
    (obj (tag "NegativeQty") (id : string))))

(type PlaceError (union string OrderError))

(export place-order)

(defn check-items (items : (Array CartItem)) : (Result nil OrderError)
  (if (= (count items) 0)
    (err (obj (tag "EmptyCart")))
    (match (find items (fn (i : CartItem) : bool (< i.qty 0)))
      [nil (ok nil)]
      [_ (err (obj (tag "NegativeQty") (id "unknown")))])))

(defn total (items : (Array CartItem)) : (Result Money PlaceError)
  (fold-left
    items
    (ok (zero))
    (fn (acc : (Result Money PlaceError)) (i : CartItem) : (Result Money PlaceError)
      (bind acc (fn (m : Money) : (Result Money PlaceError)
                  (add-money m (obj (amount (* i.price.amount i.qty))
                                    (currency i.price.currency))))))))

(defn place-order (items : (Array CartItem)) : (Result Money PlaceError)
  (do
    [_ (check-items items)]
    [t (total items)]
    (ok t)))

(example (place-order (array)) => (err (obj (tag "EmptyCart"))))
```

---

## 付録B. decimal 例

```lisp
(defn round-trip (x : number) : bool
  (= x (to-num (to-dec x))))

(example (to-num 1.50d) => 1.5)
(example (to-dec 1) => 1.000000000000000000d)
```

---

## 付録C. 実装方針（Scala 3）

処理系の型・コンポーネントの対応:

| 概念 | Scala 3 |
|---|---|
| AST / Core IR | `enum` / `sealed trait` + `case class`（全ノードに `span: Span`） |
| 結果 | `Either[E, T]` または独自 `Result` |
| 任意値 | `Option[T]` |
| 連想コンテナ | `TreeMap` / `ListMap`（出力の反復順序を決定的に） |
| 失敗 | 例外を投げず `Either` / `Option` で処理 |
| JSON | ujson |
| エラー | `Diagnostic` sealed trait |
| 埋め込みリソース | `scala.io.Source.fromResource` |
| バックエンド | `trait Backend` |

### 決定性の維持

- 乱数・時刻APIは core 内で禁止（PRNGは自前splitmix64、シード明示）。
- 連想コンテナは順序あり（TreeMap/TreeSet相当）のみ。
- 出力の反復順序は決定的に。

### 推奨ビルド設定

- Scala 3.9 LTS
- sbt 2.x
- scalacOptions: `-Werror -deprecation -feature -unchecked`
- wartremover: `Warts.unsafe` enforce（coreモジュール）

---

End of Specification v0.3.1 (P0 + P1)
