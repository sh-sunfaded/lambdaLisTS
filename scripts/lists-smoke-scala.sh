#!/usr/bin/env bash
# lists-smoke-scala.sh — Scala 3 実装版 lists CLI の実用確認スクリプト（S1..S26）
# 使い方: bash scripts/lists-smoke-scala.sh   （リポジトリルートからでも scripts/ からでも動く）
# 終了コード: 全 PASS なら 0、1つでも FAIL なら 1。結果は "SMOKE: <pass>/20" で表示。
set -u
cd "$(dirname "$0")/.."

LAUNCHER="$(mktemp)"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP" "$LAUNCHER"' EXIT

pass=0
fail=0
ok() { pass=$((pass + 1)); echo "PASS $1"; }
ng() { fail=$((fail + 1)); echo "FAIL $1 -- $2"; }
# check <S番号> <説明> <終了コード0でPASS> <失敗時メッセージ>
check() {
  if [ "$3" -eq 0 ]; then ok "S$1 $2"; else ng "S$1 $2" "$4"; fi
}

SBT=${SBT:-sbt}
$SBT -batch cli/compile >/dev/null || { echo "build failed"; exit 1; }
CSR=${CSR_CACHE:-$HOME/.cache/coursier/v1}
JARS=$(find "$CSR" -name 'scala3-library_3-*.jar' -o -name 'scala-library-3*.jar' -o -name 'ujson_3-*.jar' -o -name 'upickle-core_3-*.jar' -o -name 'geny_3-*.jar' | tr '\n' ':')
R=$(pwd)
CP="$R/lists-core/src/main/resources:$(ls -d $R/target/out/jvm/scala-*/lists-core/classes):$(ls -d $R/target/out/jvm/scala-*/lists-cli/classes):$JARS"
BIN="$TMP/lists"
printf '#!/bin/bash\nexec java -Xss512m -cp "%s" lists.cli.Main "$@"\n' "$CP" > "$BIN"
chmod +x "$BIN"

F=tests/fixtures

# S1: 正常系 compile — exit 0・stdout は []・.js/.js.map 生成
out=$($BIN compile $F/money.ume --out "$TMP/o1"); code=$?
[ "$code" -eq 0 ] && [ "$out" = "[]" ] && [ -f "$TMP/o1/money.js" ] && [ -f "$TMP/o1/money.js.map" ] && [ -f "$TMP/o1/runtime.js" ]
check 1 "compile money.ume: exit 0, stdout [], js+map+runtime.js 生成" $? "code=$code out=$out files=$(ls "$TMP/o1" 2>/dev/null | tr '\n' ' ')"

# S2: source map の sources が .ume を指す
grep -q '"sources"' "$TMP/o1/money.js.map" && grep -q 'money\.ume' "$TMP/o1/money.js.map"
check 2 "source map が .ume を指す" $? "$(cat "$TMP/o1/money.js.map" 2>/dev/null | head -c 120)"

# S3: name-convention — camelCase の defn 名が exit 1 + kind name-convention + fix.template "bad-name"
printf '(export badName)\n(defn badName (x : number) : number x)\n' > "$TMP/bad-name.ume"
out=$($BIN compile "$TMP/bad-name.ume" --out "$TMP/o3"); code=$?
if [ "$code" -eq 1 ] && printf '%s' "$out" | grep -q '"kind":"name-convention"' && printf '%s' "$out" | grep -q '"template":"bad-name"'; then
  rc=0
else
  rc=1
fi
check 3 "name-convention: exit 1 + kind name-convention + fix.template bad-name" $rc "code=$code out=$out"

# S4: パースエラー — exit 1 + kind parse-error
out=$($BIN compile $F/broken.ume --out "$TMP/o4"); code=$?
[ "$code" -eq 1 ] && printf '%s' "$out" | grep -q '"kind":"parse-error"'
check 4 "broken.ume: exit 1 + parse-error" $? "code=$code out=$out"

# S5: 網羅性エラー — exit 1 + non-exhaustive
out=$($BIN compile $F/stock.ume --out "$TMP/o5"); code=$?
[ "$code" -eq 1 ] && printf '%s' "$out" | grep -q '"kind":"non-exhaustive"'
check 5 "stock.ume: exit 1 + non-exhaustive" $? "code=$code out=$out"

# S6: エフェクト違反 — exit 1 + effect-violation
out=$($BIN compile $F/effects.ume --out "$TMP/o6"); code=$?
[ "$code" -eq 1 ] && printf '%s' "$out" | grep -q '"kind":"effect-violation"'
check 6 "effects.ume: exit 1 + effect-violation" $? "code=$code out=$out"

# S7: fmt は in-place で書き換える — exit 0 + stdout []
cp $F/money.ume "$TMP/fmt1.ume"
before=$(cat "$TMP/fmt1.ume")
out=$($BIN fmt "$TMP/fmt1.ume"); code=$?
after=$(cat "$TMP/fmt1.ume")
[ "$code" -eq 0 ] && [ "$out" = "[]" ] && [ "$before" != "$after" ]
check 7 "fmt: exit 0 + [] + in-place 変更" $? "code=$code out=$out"

# S8: fmt は冪等
out=$($BIN fmt "$TMP/fmt1.ume"); code=$?
[ "$code" -eq 0 ] && [ "$after" = "$(cat "$TMP/fmt1.ume")" ]
check 8 "fmt: 冪等" $? "code=$code"

# S9: パースエラーのファイルは fmt で変更しない — exit 1
cp $F/broken.ume "$TMP/fmt2.ume"
before=$(cat "$TMP/fmt2.ume")
out=$($BIN compile "$TMP/fmt2.ume" >/dev/null 2>&1; $BIN fmt "$TMP/fmt2.ume"); code=$?
[ "$code" -eq 1 ] && [ "$before" = "$(cat "$TMP/fmt2.ume")" ]
check 9 "fmt: パースエラー時は exit 1 + ファイル不変" $? "code=$code"

# S10: REPL eval は ok:true を返す
printf '{"op":"eval","src":"(defn three () : number 3)"}\n' | $BIN repl | grep -q '"ok":true'
check 10 "repl eval: ok:true" $? "$(printf '{"op":"eval","src":"(defn three () : number 3)"}\n' | $BIN repl)"

# S11: REPL type-of は型を返す
printf '{"op":"type-of","src":"(+ 1 2)"}\n' | $BIN repl | grep -q '"type":"number"'
check 11 "repl type-of: number" $? "$(printf '{"op":"type-of","src":"(+ 1 2)"}\n' | $BIN repl)"

# S12: REPL test は example を実行して pass を返す
printf '{"op":"eval","src":"(example (+ 1 2) => 3)"}\n{"op":"test"}\n' | $BIN repl | grep -q '"pass":true'
check 12 "repl test: example pass" $? "$(printf '{"op":"eval","src":"(example (+ 1 2) => 3)"}\n{"op":"test"}\n' | $BIN repl)"

# S13: --backend js を明示しても exit 0
out=$($BIN compile $F/money.ume --out "$TMP/o13" --backend js); code=$?
[ "$code" -eq 0 ] && [ "$out" = "[]" ]
check 13 "compile --backend js: exit 0" $? "code=$code out=$out"

# S14: 未知バックエンドは exit 2
$BIN compile $F/money.ume --out "$TMP/o14" --backend bogus >/dev/null 2>&1; code=$?
[ "$code" -eq 2 ]
check 14 "compile --backend bogus: exit 2" $? "code=$code"

# S15: import-not-found — exit 1 + kind import-not-found
out=$($BIN compile $F/mod-missing.ume --out "$TMP/o15"); code=$?
[ "$code" -eq 1 ] && printf '%s' "$out" | grep -q '"kind":"import-not-found"'
check 15 "mod-missing.ume: exit 1 + import-not-found" $? "code=$code out=$out"

# S16: 複数ファイル compile — exit 0 + cart.js が money.js を import
out=$($BIN compile $F/money.ume $F/cart.ume --out "$TMP/o16"); code=$?
[ "$code" -eq 0 ] && grep -q 'money\.js' "$TMP/o16/cart.js"
check 16 "money+cart: exit 0 + cart.js が money.js を import" $? "code=$code out=$out"

# S17: 生成JSを Node で実行 — money.js の example が ok
node "$TMP/o1/money.js" > "$TMP/n17.txt" 2>&1; code=$?
[ "$code" -eq 0 ] && grep -q ': ok' "$TMP/n17.txt"
check 17 "node money.js: example ok" $? "code=$code out=$(head -c 120 "$TMP/n17.txt")"

# S18: 生成JSを Node で実行 — cart.js（money.js と同階層）も ok
node "$TMP/o16/cart.js" > "$TMP/n18.txt" 2>&1; code=$?
[ "$code" -eq 0 ] && grep -q ': ok' "$TMP/n18.txt"
check 18 "node cart.js: example ok" $? "code=$code out=$(head -c 120 "$TMP/n18.txt")"

# S19: 末尾再帰 1e6 が Node でも定数スタックで成功
out=$($BIN compile $F/tail-self.ume --out "$TMP/o19"); code=$?
[ "$code" -eq 0 ] && node "$TMP/o19/tail-self.js" >/dev/null 2>&1
check 19 "tail-self.ume: compile+node 実行 exit 0（1e6 末尾再帰）" $? "compile code=$code"

# S20: stdlib-edge.ume の全 example（70件）が interp/JS の双方で ok
out=$($BIN compile $F/stdlib-edge.ume --out "$TMP/o20"); code=$?
n_ok=0
if [ "$code" -eq 0 ]; then
  node "$TMP/o20/stdlib-edge.js" > "$TMP/n20.txt" 2>&1 && n_ok=$(grep -c ': ok' "$TMP/n20.txt" || true)
fi
[ "$code" -eq 0 ] && [ "$n_ok" -eq 70 ]
check 20 "stdlib-edge.ume: 70/70 examples ok in node" $? "compile code=$code ok=$n_ok"

# S21: defn! がモック host で動き、呼び出しが host-log に記録される（M21, host DI）
printf '%s\n' \
  '{"id":1,"op":"eval","src":"(effect log : (fn (s : string) : nil))\n(defn! f (host : (obj (log : (fn (s : string) : nil)))) (s : string) : nil (log! s))"}' \
  '{"id":2,"op":"eval","src":"(example (f host \"smoke\") => nil)"}' \
  '{"id":3,"op":"test"}' \
  '{"id":4,"op":"host-log"}' \
  '{"id":5,"op":"quit"}' | $BIN repl --host mock > "$TMP/s21.txt" 2>&1; code=$?
n_pass=$(grep -c '"pass":true' "$TMP/s21.txt" || true)
n_rec=$(grep -c '"effect":"log"' "$TMP/s21.txt" || true)
[ "$code" -eq 0 ] && [ "$n_pass" -ge 1 ] && [ "$n_rec" -ge 1 ]
check 21 "repl --host mock: defn! example pass + host-log に呼び出し記録" $? "code=$code pass=$n_pass rec=$n_rec out=$(head -c 200 "$TMP/s21.txt")"

# S22: REPL prop — money.ume の prop がシード付きで 100試行 pass（M22）
printf '%s\n' \
  '{"id":1,"op":"reload","file":"tests/fixtures/money.ume"}' \
  '{"id":2,"op":"prop","name":"add-money commutative","seed":"0x2A"}' \
  '{"id":3,"op":"quit"}' | $BIN repl > "$TMP/s22.txt" 2>&1; code=$?
[ "$code" -eq 0 ] && grep -q '"ok":true' "$TMP/s22.txt" && grep -q '"trials":100' "$TMP/s22.txt" && grep -q '"seed":"0x000000000000002A"' "$TMP/s22.txt"
check 22 "repl prop: money.ume の prop が seed=0x2A・100試行で pass" $? "code=$code out=$(head -c 200 "$TMP/s22.txt")"

# S23: 偽 prop — 反例・縮小・シードが機械可読 JSON で返る（M22）
printf '%s\n' \
  '{"id":1,"op":"eval","src":"(prop \"neg\" (forall [(x : number)] (< x 0)))"}' \
  '{"id":2,"op":"prop","name":"neg","seed":"0x7"}' \
  '{"id":3,"op":"quit"}' | $BIN repl > "$TMP/s23.txt" 2>&1; code=$?
[ "$code" -eq 0 ] && grep -q '"ok":false' "$TMP/s23.txt" && grep -q '"counterexample"' "$TMP/s23.txt" && grep -qE '"shrunk":\{"x":0(\.0)?\}' "$TMP/s23.txt" && grep -q '"seed":"0x0000000000000007"' "$TMP/s23.txt"
check 23 "repl prop: 偽 prop に反例・縮小(x=0)・シードが機械可読で返る" $? "code=$code out=$(head -c 240 "$TMP/s23.txt")"

# S24: decimal — compile+node で全 example が通り、印字は SCALE 桁固定の平書き（M23）
out=$($BIN compile $F/decimal-edge.ume --out "$TMP/o24"); code=$?
n_ok=0
if [ "$code" -eq 0 ]; then
  node "$TMP/o24/decimal-edge.js" > "$TMP/n24.txt" 2>&1 && n_ok=$(grep -c ': ok' "$TMP/n24.txt" || true)
fi
[ "$code" -eq 0 ] && [ "$n_ok" -eq 18 ] && grep -q '"tag":"Dec","value":"3.750000000000000000"' "$TMP/n24.txt"
check 24 "decimal-edge.ume: 18/18 ok in node（BigInt lowering・SCALE桁印字）" $? "code=$code ok=$n_ok out=$(head -c 200 "$TMP/n24.txt")"

# S25: 不正な --seed は exit 2
$BIN compile $F/money.ume --out "$TMP/o25" --seed abc >/dev/null 2>&1; code=$?
[ "$code" -eq 2 ]
check 25 "compile --seed abc: exit 2" $? "code=$code"

# S26: 未知の --host は exit 2
$BIN repl --host bogus </dev/null >/dev/null 2>&1; code=$?
[ "$code" -eq 2 ]
check 26 "repl --host bogus: exit 2" $? "code=$code"

echo "SMOKE: $pass/$((pass+fail))"
[ "$fail" -eq 0 ]
