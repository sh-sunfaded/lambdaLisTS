import UmeLisp.Semantics.BigStep
import Lean.Data.Json
/-! ステージ7 差分テスト: Scala が出した Core IR を Lean のモデルで評価し、Scala インタプリタの値と比べる。
`lake env lean --run scripts/stage7/Diff.lean dump.jsonl` -/
open Lean UmeLisp

/-! ## 差分テスト用の Model（Scala 実装に寄せた値。証明には使わない） -/

/-- 有限な Float の正確な値 m·2^e（符号は別）。 -/
def ratParts (x : Float) : Bool × Nat × Int :=
  let b := x.toBits.toNat
  let s := b / 2 ^ 63 == 1
  let ex : Nat := (b / 2 ^ 52) % 2 ^ 11
  let fr : Nat := b % 2 ^ 52
  if ex == 0 then (s, fr, -1074) else (s, fr + 2 ^ 52, (ex : Int) - 1075)

/-- num·10^a / den と 2 進の値の比較用: 値 m·2^e を分数 (p, q) にする。 -/
def asFrac (m : Nat) (e : Int) : Nat × Nat :=
  if e ≥ 0 then (m * 2 ^ e.toNat, 1) else (m, 2 ^ (-e).toNat)

def ofSci (d : Nat) (s : Int) : Float :=
  if s ≥ 0 then OfScientific.ofScientific d true s.toNat else OfScientific.ofScientific d false (-s).toNat

/-- 正の有限値の最短の 10 進表記（数字列、小数点の位置 n: 値 = 0.D × 10^n）。 -/
def shortestDigits (x : Float) : String × Int := Id.run do
  let (_, m, e) := ratParts x
  let (p, q) := asFrac m e
  -- k: 10^k ≤ p/q < 10^(k+1)
  let mut k : Int := 0
  let pw (j : Int) : Nat × Nat := if j ≥ 0 then (10 ^ j.toNat, 1) else (1, 10 ^ (-j).toNat)
  -- 粗い初期値
  let digitsP := (toString p).length
  let digitsQ := (toString q).length
  k := (digitsP : Int) - digitsQ
  for _ in [0:4] do
    let (a, b) := pw k
    if p * b < a * q then k := k - 1
    else
      let (a', b') := pw (k + 1)
      if p * b' ≥ a' * q then k := k + 1
  for prec in [1:18] do
    let s : Int := (prec : Int) - 1 - k
    -- d = round_half_even(p/q · 10^s)
    let (num, den) := if s ≥ 0 then (p * 10 ^ s.toNat, q) else (p, q * 10 ^ (-s).toNat)
    let d0 := num / den
    let r := num % den
    let d := if 2 * r > den then d0 + 1 else if 2 * r < den then d0 else (if d0 % 2 == 0 then d0 else d0 + 1)
    if ofSci d s == x then
      let ds := toString d
      let ds := (ds.toList.reverse.dropWhile (· == '0')).reverse
      return (String.ofList ds, (toString d).length - s)
  return (toString p, 0)

/-- JS の Number#toString（§11.6）。 -/
def jsNum (x : Float) : String :=
  if x.isNaN then "NaN"
  else if x.isInf then (if x < 0 then "-Infinity" else "Infinity")
  else if x == 0 then "0"
  else
    let neg := x < 0
    let (d, n) := shortestDigits (if neg then -x else x)
    let len : Int := d.length
    let body :=
      if len ≤ n && n ≤ 21 then d ++ String.ofList (List.replicate (n - len).toNat '0')
      else if 0 < n && n ≤ 21 then String.ofList (d.toList.take n.toNat) ++ "." ++ String.ofList (d.toList.drop n.toNat)
      else if -6 < n && n ≤ 0 then "0." ++ String.ofList (List.replicate (-n).toNat '0') ++ d
      else
        let e := n - 1
        let mant := if d.length > 1 then String.ofList (d.toList.take 1) ++ "." ++ String.ofList (d.toList.drop 1) else d
        mant ++ "e" ++ (if e ≥ 0 then "+" else "-") ++ toString e.natAbs
    (if neg then "-" else "") ++ body

def toDecX (x : Float) : Option Int :=
  if x.isNaN || x.isInf then none
  else if x == 0 then some 0
  else
    let neg := x < 0
    let (d, n) := shortestDigits (if neg then -x else x)
    let dn := d.toNat!
    -- 値 = dn · 10^(n - len)。スケール 18 で half-up
    let sh : Int := n - d.length + 18
    let v : Nat := if sh ≥ 0 then dn * 10 ^ sh.toNat else
      let den := 10 ^ (-sh).toNat
      let q := dn / den
      if 2 * (dn % den) ≥ den then q + 1 else q
    some (if neg then -(v : Int) else v)

def toNumX (d : Int) : Float :=
  let f := ofSci d.natAbs 18 |> fun _ => (OfScientific.ofScientific d.natAbs true 18 : Float)
  if d < 0 then -f else f

/-- IEEE 754 の剰余（C の fmod、Java/JS の `%`）。結果は常に正確に表せるので整数演算で求める。 -/
def modX (x y : Float) : Float :=
  if x.isNaN || y.isNaN || x.isInf || y == 0 then 0 / 0
  else if y.isInf || x == 0 then x
  else
    let (sx, mx, ex) := ratParts x
    let (_, my, ey) := ratParts y
    let e := min ex ey
    let X := mx * 2 ^ (ex - e).toNat
    let Y := my * 2 ^ (ey - e).toNat
    let r := Float.scaleB (Float.ofNat (X % Y)) e
    if sx then -r else r

/-- Scala の NumFmt.print（指数表記なし、-0 は "-0"、NaN / Infinity / -Infinity）。 -/
def plainNum (x : Float) : String :=
  if x.isNaN then "NaN"
  else if x.isInf then (if x < 0 then "-Infinity" else "Infinity")
  else if x == 0 then (if (1 / x) < 0 then "-0" else "0")
  else
    let neg := x < 0
    let (d, n) := shortestDigits (if neg then -x else x)
    let len : Int := d.length
    let body :=
      if len ≤ n then d ++ String.ofList (List.replicate (n - len).toNat '0')
      else if 0 < n then String.ofList (d.toList.take n.toNat) ++ "." ++ String.ofList (d.toList.drop n.toNat)
      else "0." ++ String.ofList (List.replicate (-n).toNat '0') ++ d
    (if neg then "-" else "") ++ body

def MX : Model where
  toDec := toDecX
  toNum := toNumX
  printNum := plainNum
  numMod := modX
  funEq _ _ := false

/-! ## JSON から Core IR へ -/

def builtins : List (String × Prim) :=
  [("+", .add), ("-", .sub), ("*", .mul), ("/", .div), ("<", .lt), (">", .gt), ("<=", .le), (">=", .ge),
   ("=", .eq), ("mod", .mod), ("abs", .abs), ("min", .min), ("max", .max), ("not", .not), ("str", .str),
   ("str-concat", .strConcat), ("str-slice", .strSlice), ("len", .len), ("contains?", .contains),
   ("split", .split), ("array", .array), ("nth", .nth), ("count", .count), ("slice", .slice), ("push", .push),
   ("concat", .concat), ("map", .map), ("filter", .filter), ("fold-left", .foldLeft), ("find", .find),
   ("any?", .any), ("all?", .all), ("ok", .ok), ("err", .err), ("bind", .bind), ("map-result", .mapResult),
   ("traverse", .traverse), ("to-dec", .toDec), ("to-num", .toNum)]

def litOf (j : Json) : Except String Lit := do
  match j with
  | .str "Nil" => return .nil
  | _ =>
    if let .ok s := j.getObjValAs? String "Num" then return .num (Float.ofBits s.toNat!.toUInt64)
    if let .ok s := j.getObjValAs? String "Dec" then return .dec s.toInt!
    if let .ok s := j.getObjValAs? String "Str" then return .str s
    if let .ok b := j.getObjValAs? Bool "Bool" then return .bool b
    throw s!"lit {j}"

partial def patOf (j : Json) : Except String (Pat × List String) := do
  match j with
  | .str "_" => return (.wild, [])
  | _ =>
    if let .ok n := j.getObjValAs? String "Var" then return (.var n, [n])
    if let .ok l := j.getObjVal? "Lit" then return (.lit (← litOf l), [])
    if let .ok (.arr fs) := j.getObjVal? "Obj" then
      let mut out := []
      let mut bs := []
      for f in fs do
        let k ← (← f.getArrVal? 0).getStr?
        let (p, b) ← patOf (← f.getArrVal? 1)
        out := out ++ [(k, p)]; bs := bs ++ b
      return (.obj out, bs)
    if let .ok (.arr ps) := j.getObjVal? "Arr" then
      let rs ← ps.toList.mapM patOf
      return (.arr (rs.map (·.1)), rs.flatMap (·.2))
    if let .ok (.arr ps) := j.getObjVal? "Or" then
      let rs ← ps.toList.mapM patOf
      return (.or (rs.map (·.1)), rs.flatMap (·.2))
    throw s!"pat {j}"

partial def exprOf (globals : List String) (scope : List String) (j : Json) : Except String Expr := do
  let go := exprOf globals
  if let .ok l := j.getObjVal? "Lit" then return .lit (← litOf l)
  if let .ok x := j.getObjValAs? String "Var" then
    if scope.contains x || globals.contains x then return .var x
    match builtins.lookup x with
    | some p => return .prim p
    | none => return .var x
  if let .ok o := j.getObjVal? "Lam" then
    let ps ← (← o.getObjValAs? (Array String) "params").toList |> pure
    let body ← go (ps.reverse ++ scope) (← o.getObjVal? "body")
    let pure ← o.getObjValAs? Bool "pure"
    return .lam (ps.map (·, Ty.nil)) .nil body pure
  if let .ok o := j.getObjVal? "App" then
    let f ← go scope (← o.getObjVal? "f")
    let args ← (← o.getObjValAs? (Array Json) "args").toList.mapM (go scope)
    return .app f args
  if let .ok o := j.getObjVal? "Let" then
    let x ← o.getObjValAs? String "name"
    return .let_ x (← go scope (← o.getObjVal? "rhs")) (← go (x :: scope) (← o.getObjVal? "body"))
  if let .ok o := j.getObjVal? "If" then
    return .ite (← go scope (← o.getObjVal? "c")) (← go scope (← o.getObjVal? "t")) (← go scope (← o.getObjVal? "e"))
  if let .ok o := j.getObjVal? "Match" then
    let s ← go scope (← o.getObjVal? "s")
    let arms ← (← o.getObjValAs? (Array Json) "arms").toList.mapM fun a => do
      let (p, bs) ← patOf (← a.getObjVal? "p")
      return (p, ← go (bs ++ scope) (← a.getObjVal? "b"))
    return .match_ s arms
  if let .ok (.arr fs) := j.getObjVal? "Obj" then
    let out ← fs.toList.mapM fun f => do
      return ((← (← f.getArrVal? 0).getStr?), ← go scope (← f.getArrVal? 1))
    return .obj out
  if let .ok o := j.getObjVal? "Field" then
    return .field (← go scope (← o.getObjVal? "o")) (← o.getObjValAs? String "n")
  if let .ok o := j.getObjVal? "Do" then
    let mut sc := scope
    let mut bs := []
    for b in (← o.getObjValAs? (Array Json) "binds") do
      let nm ← (← b.getArrVal? 0).getStr?
      bs := bs ++ [(some nm, ← go sc (← b.getArrVal? 1))]
      sc := nm :: sc
    return .do_ bs (← go sc (← o.getObjVal? "body"))
  if let .ok _ := j.getObjVal? "EffectCall" then throw "effect"
  if let .ok _ := j.getObjVal? "Error" then throw "error-node"
  throw s!"expr {j}"

/-! ## 値の正規形（Scala 側と同じ書式） -/

def cps (s : String) : String := ".".intercalate (s.toList.map fun c => toString c.toNat)

partial def canon : Val → String
  | .nil => "nil"
  | .num x => if x.isNaN then "nNaN" else "n" ++ toString x.toBits.toNat
  | .dec d => "d" ++ toString d
  | .str s => "s" ++ cps s
  | .bool b => if b then "T" else "F"
  | .arr xs => "[" ++ ",".intercalate (xs.map canon) ++ "]"
  | .obj fs => "{" ++ ",".intercalate (fs.map fun (k, v) => cps k ++ ":" ++ canon v) ++ "}"
  | .ok v => "ok(" ++ canon v ++ ")"
  | .err v => "err(" ++ canon v ++ ")"
  | _ => "fn"

def resultStr : Res Val → String
  | (.ok v, _) => canon v
  | (.error (.rt .decDivZero), _) => "E:divzero"
  | (.error (.rt .decOverflow), _) => "E:overflow"
  | (.error (.rt .depthExceeded), _) => "E:depth"
  | (.error (.wrong m), _) => "E:other(wrong: " ++ m ++ ")"
  | (.error .timeout, _) => "E:timeout"

def main (args : List String) : IO Unit := do
  let fuel := (← IO.getEnv "FUEL").bind String.toNat? |>.getD 200000
  let mut same := 0
  let mut diff := 0
  let mut skip := 0
  for path in args do
    for line in (← IO.FS.lines path) do
      if line.isEmpty then continue
      let j ← IO.ofExcept (Json.parse line)
      let file ← IO.ofExcept (j.getObjValAs? String "file")
      let dsJ ← IO.ofExcept (j.getObjValAs? (Array Json) "defs")
      let names := (← IO.ofExcept (dsJ.toList.mapM fun d => d.getObjValAs? String "name"))
      let prog : Except String Prog := dsJ.toList.mapM fun d => do
        let n ← d.getObjValAs? String "name"
        let ps := (← d.getObjValAs? (Array String) "params").toList
        let b ← exprOf names ps.reverse (← d.getObjVal? "body")
        return { name := n, params := ps.map (·, Ty.nil), ret := .nil, body := b, pure := true }
      match prog with
      | .error e => IO.println s!"SKIP {file}: {e}"; skip := skip + 1
      | .ok P =>
        for ex in (← IO.ofExcept (j.getObjValAs? (Array Json) "examples")) do
          let pth ← IO.ofExcept (ex.getObjValAs? String "path")
          let sc ← IO.ofExcept (ex.getObjValAs? String "scala")
          let typed := (ex.getObjValAs? Bool "typed").toOption.getD true
          match ex.getObjVal? "actual" >>= exprOf names [] with
          | .error e => IO.println s!"SKIP {file} {pth}: {e}"; skip := skip + 1
          | .ok e =>
            let r := resultStr (run MX P fuel e)
            let scK := if sc.startsWith "E:" then sc else sc
            let lk := if r.startsWith "E:other" then "E:other" else r
            if lk == scK then same := same + 1
            else
              diff := diff + 1
              IO.println s!"DIFF {file} {pth} typed={typed}\n  lean : {r}\n  scala: {sc}"
  IO.println s!"same={same} diff={diff} skip={skip}"
