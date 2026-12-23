import UmeLisp.Semantics.Decimal
/-! ステージ4 差分テストの入力と期待値を Lean のモデルから作る。
`lake env lean --run scripts/DecDiff.lean > cases.txt`
各行: 番号|演算|左|右|期待値（OK:印字 または ERR:種別） -/
open UmeLisp.Decimal

def S' : Int := (S : Int)

def edges : List Int :=
  [0, 1, -1, 2, 3, 7, S', -S', S' / 2, -(S' / 2), S' / 2 - 1, S' / 2 + 1, -(S' / 2 + 1),
   3 * S', 10 ^ 20, -(10 ^ 20), 2 ^ 64, -(2 ^ 64), 10 ^ 36, -(10 ^ 36),
   1234567890123456789, 999999999999999999, decMax, decMin, decMax - 1, decMin + 1,
   2 ^ 126, -(2 ^ 126), 13043817825332782212, -13043817825332782213]

/-- 線形合同法（決定的な疑似乱数）。 -/
def lcg (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def randInts : Nat → Nat → List Int
  | 0, _ => []
  | n + 1, seed =>
    let s1 := lcg seed
    let s2 := lcg s1
    let s3 := lcg s2
    let digits := s1 % 39 + 1
    let mag := ((s2 * 2 ^ 64 + s3) % 10 ^ digits : Nat)
    let v : Int := if s1 % 2 = 0 then mag else -(mag : Int)
    (if inRange v then [v] else []) ++ randInts n s3

def opName : Nat → String
  | 0 => "+" | 1 => "-" | 2 => "*" | _ => "/"

def runOp : Nat → Int → Int → Except Err Int
  | 0, a, b => add a b | 1, a, b => sub a b | 2, a, b => mul a b | _, a, b => div a b

def showRes : Except Err Int → String
  | .ok x => "OK:" ++ fmt x
  | .error .divZero => "ERR:decimal-division-by-zero"
  | .error .overflow => "ERR:decimal-overflow"

def main : IO Unit := do
  let rs := randInts 600 20261223
  let pairs := (edges.flatMap fun a => edges.map fun b => (a, b)) ++
    ((rs.zip rs.reverse).filter fun (a, b) => a ≠ b)
  let mut i := 0
  for (a, b) in pairs do
    for op in [0, 1, 2, 3] do
      IO.println s!"{i}|{opName op}|{fmt a}d|{fmt b}d|{showRes (runOp op a b)}"
      i := i + 1
