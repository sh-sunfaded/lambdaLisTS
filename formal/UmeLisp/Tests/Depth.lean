import UmeLisp.Tests.Eval
/-!
# 呼び出し深さの差分テストの形（ステージ6）

実装（インタプリタと JS）で上限付近を比べた形を、モデルでも評価する。モデルはインタプリタと同じ数え方。
-/
namespace UmeLisp.Tests
open UmeLisp

private def ifz (n : Expr) (z e : Expr) : Expr := .ite (pr .eq [n, num 0]) z e
private def dec1 (x : String) : Expr := pr .sub [v x, num 1]

/-- D: 非末尾の再帰が、末尾呼び出しだけをする補助関数を経由する。
    (defn f (n) (if (= n 0) 0 (+ 1 (h (- n 1))))) (defn h (m) (f m)) -/
def pD : Prog :=
  [{ name := "f", params := [("n", .num)], ret := .num, pure := true,
     body := ifz (v "n") (num 0) (pr .add [num 1, call "h" [dec1 "n"]]) },
   { name := "h", params := [("m", .num)], ret := .num, pure := true, body := call "f" [v "m"] }]

/-- E: 最深部から再帰しない関数へ末尾呼び出しを 3 回つなぐ。
    (defn f (n) (if (= n 0) (g 0) (+ 1 (f (- n 1))))) (defn g (x) (h x)) (defn h (x) (k x)) (defn k (x) x) -/
def pE : Prog :=
  [{ name := "f", params := [("n", .num)], ret := .num, pure := true,
     body := ifz (v "n") (call "g" [num 0]) (pr .add [num 1, call "f" [dec1 "n"]]) },
   { name := "g", params := [("x", .num)], ret := .num, pure := true, body := call "h" [v "x"] },
   { name := "h", params := [("x", .num)], ret := .num, pure := true, body := call "k" [v "x"] },
   { name := "k", params := [("x", .num)], ret := .num, pure := true, body := v "x" }]

def goP (P : Prog) (e : Expr) : String := showR (run M P 10000000 e)

-- モデル（= インタプリタ）では D も E も 9999 まで通り 10000 で上限超過。JS は D が 4999、E が 9996 まで（報告書）。
#guard goP pD (call "f" [num 9999]) == "ok 9999.000000"
#guard goP pD (call "f" [num 10000]) == "depth-exceeded"
#guard goP pE (call "f" [num 9999]) == "ok 9999.000000"
#guard goP pE (call "f" [num 10000]) == "depth-exceeded"

end UmeLisp.Tests
