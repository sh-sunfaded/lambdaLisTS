/-!
# decimal の算術（仕様 §11.2）

Scala 実装 `lists.util.Decimal` に対応する。値はスケール済み整数（実数値 × 10^18）。
ステージ1では定義だけを置き、性質の証明はステージ4で行う。
-/
namespace UmeLisp.Decimal

def scale : Nat := 18
def S : Nat := 10 ^ scale
/-- i128 の最大値 2^127 - 1。 -/
def decMax : Int := 2 ^ 127 - 1
/-- i128 の最小値 -2^127。 -/
def decMin : Int := -(2 ^ 127)

inductive Err where
  | divZero   -- decimal-division-by-zero
  | overflow  -- decimal-overflow
  deriving Repr, DecidableEq

def inRange (x : Int) : Bool := decMin ≤ x && x ≤ decMax

def check (x : Int) : Except Err Int :=
  if inRange x then .ok x else .error .overflow

def add (a b : Int) : Except Err Int := check (a + b)
def sub (a b : Int) : Except Err Int := check (a - b)

/-- 絶対値の商を half-away-from-zero で丸める（余りの2倍が除数以上なら切り上げ）。 -/
def roundHalfAway (num den : Nat) : Nat :=
  let q := num / den
  let r := num % den
  if 2 * r ≥ den then q + 1 else q

def signed (neg : Bool) (q : Nat) : Except Err Int :=
  check (if neg then -(q : Int) else (q : Int))

/-- `(a * b) / S` を half-away で丸める。 -/
def mul (a b : Int) : Except Err Int :=
  signed (a.sign * b.sign < 0) (roundHalfAway (a.natAbs * b.natAbs) S)

/-- `(a * S) / b` を half-away で丸める。`b = 0` は decimal-division-by-zero。 -/
def div (a b : Int) : Except Err Int :=
  if b = 0 then .error .divZero
  else signed (a.sign * b.sign < 0) (roundHalfAway (a.natAbs * S) b.natAbs)

/-- 小数点以下ちょうど 18 桁で印字する（§11.6）。 -/
def fmt (x : Int) : String :=
  let a := x.natAbs
  let i := a / S
  let f := toString (a % S)
  let pad := String.ofList (List.replicate (scale - f.length) '0')
  (if x < 0 then "-" else "") ++ toString i ++ "." ++ pad ++ f

end UmeLisp.Decimal
