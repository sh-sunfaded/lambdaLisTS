import UmeLisp.Semantics.BigStep
/-!
# 評価器の動作確認（定理ではなく実行による確認。`#guard` は証明に使われない）
-/
namespace UmeLisp.Tests
open UmeLisp

def M : Model := Model.naive

def showR (r : Res Val) : String :=
  match r.1 with
  | .ok v => "ok " ++ valPrint M v
  | .error (.rt .decDivZero) => "decimal-division-by-zero"
  | .error (.rt .decOverflow) => "decimal-overflow"
  | .error (.rt .depthExceeded) => "depth-exceeded"
  | .error (.wrong m) => "wrong: " ++ m
  | .error .timeout => "timeout"

def num (x : Float) : Expr := .lit (.num x)
def v (x : String) : Expr := .var x
def call (f : String) (args : List Expr) : Expr := .app (.var f) args
def pr (p : Prim) (args : List Expr) : Expr := .app (.prim p) args

/-- (defn fact (n : number) : number (if (<= n 1) 1 (* n (fact (- n 1))))) -/
def fact : Defn :=
  { name := "fact", params := [("n", .num)], ret := .num, pure := true,
    body := .ite (pr .le [v "n", num 1]) (num 1)
      (pr .mul [v "n", call "fact" [pr .sub [v "n", num 1]]]) }

/-- 末尾再帰: (defn loop (n : number) : number (if (= n 0) 0 (loop (- n 1)))) -/
def loopD : Defn :=
  { name := "loop", params := [("n", .num)], ret := .num, pure := true,
    body := .ite (pr .eq [v "n", num 0]) (num 0) (call "loop" [pr .sub [v "n", num 1]]) }

/-- 非末尾再帰: (defn deep (n : number) : number (if (= n 0) 0 (+ 1 (deep (- n 1))))) -/
def deepD : Defn :=
  { name := "deep", params := [("n", .num)], ret := .num, pure := true,
    body := .ite (pr .eq [v "n", num 0]) (num 0) (pr .add [num 1, call "deep" [pr .sub [v "n", num 1]]]) }

def P : Prog := [fact, loopD, deepD]
def go (e : Expr) : String := showR (run M P 10000000 e)

#guard go (call "fact" [num 5]) == "ok 120.000000"
-- 末尾呼び出しは深さを増やさない（§8.5）
#guard go (call "loop" [num 50000]) == "ok 0.000000"
-- 非末尾の深さは 10000 まで、10001 で上限超過
#guard go (call "deep" [num 9999]) == "ok 9999.000000"
#guard go (call "deep" [num 10000]) == "depth-exceeded"
-- do の早期リターン（§8.4）: Err なら後続の束縛と本体を評価しない
#guard go (.do_ [(some "x", pr .err [.lit (.str "e")]), (some "y", .var "unbound")] (pr .ok [v "x"])) == "ok (err e)"
#guard go (.do_ [(some "x", pr .ok [num 1])] (pr .ok [v "x"])) == "ok (ok 1.000000)"
-- decimal（§11.2）: half-away 丸めとゼロ除算
-- 0.000000000000000005 * 0.5 = 0.0000000000000000025 → 0.000000000000000003
#guard go (pr .mul [.lit (.dec 5), .lit (.dec 500000000000000000)]) == "ok 0.000000000000000003"
#guard go (pr .mul [.lit (.dec (-5)), .lit (.dec 500000000000000000)]) == "ok -0.000000000000000003"
#guard go (pr .div [.lit (.dec 1), .lit (.dec 0)]) == "decimal-division-by-zero"
#guard go (pr .add [.lit (.dec Decimal.decMax), .lit (.dec 1)]) == "decimal-overflow"
-- 型の誤りは wrong（ステージ0で見つけた P1 の実行時の形）
#guard go (pr .add [pr .nth [pr .array [num 1], num 5], num 1]) == "wrong: 組み込み関数の引数の型または数が合いません"
-- match とパターン
#guard go (.match_ (.obj [("tag", .lit (.str "B"))]) [(.obj [("tag", .lit (.str "A"))], num 1)]) == "wrong: match がどのアームにも合致しません"
#guard go (.match_ (pr .array [num 1, num 2]) [(.arr [.var "a", .wild], v "a")]) == "ok 1.000000"
-- 高階関数と split
#guard go (pr .map [pr .array [num 1, num 2], .lam [("x", .num)] .num (pr .mul [v "x", num 2]) true]) == "ok [2.000000 4.000000]"
#guard go (pr .split [.lit (.str "a,b,"), .lit (.str ",")]) == "ok [a b ]"
#guard go (pr .split [.lit (.str "ab"), .lit (.str "")]) == "ok [a b]"

end UmeLisp.Tests
