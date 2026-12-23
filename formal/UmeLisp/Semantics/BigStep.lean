import UmeLisp.Semantics.Prim
/-!
# 燃料つき big-step 意味論（仕様 §8、§7.5、§12.6）

Scala 実装 `lists.eval.Interp`（evalCore / loop / apply / applyBuiltin / matchValue）を写したもの。

- 評価は正格・引数は左から右（§8.1）。if・match は選ばれた分岐だけを評価する。
- 結果は値か `Halt`。`Halt` は次の3種類（ステージ0の Q2）:
  - `rt e`: 仕様が許す実行時エラー（decimal のゼロ除算・範囲外、MAX_CALL_DEPTH 超過）
  - `wrong msg`: 型の誤り（演算の型違い、match 不一致、フィールド欠如、未束縛など）。型安全性はこれが起きないことを言う
  - `timeout`: 燃料切れ（停止しない計算の近似）
- 呼び出し深さ（§8.5）は実装と同じ数え方: 非末尾位置で活性中の名前つき閉包（`defn`）の数。
  `entered` は「いま名前つき関数の本体の末尾位置にいる」ことを表し、そこでの名前つき呼び出しは深さを増やさない。
  非末尾位置の部分式（`evalCore`）は評価後に深さを元に戻す。
- 実装にある式のネスト上限（`MaxNest = 1000000`、仕様外の安全網）と defn 呼び出し回数の記録は写していない。
-/
namespace UmeLisp

/-- §8.5 `MAX_CALL_DEPTH`。 -/
def maxCallDepth : Nat := 10000

inductive RtErr where
  | decDivZero
  | decOverflow
  | depthExceeded
  deriving Repr, DecidableEq

inductive Halt where
  | rt (e : RtErr)
  | wrong (msg : String)
  | timeout
  deriving Repr

abbrev Env := List (String × Val)

/-- 評価状態: 呼び出し深さと host 呼び出しの記録（§10.1 host-log）。 -/
structure St where
  depth : Nat := 0
  log : List (String × List Val) := []

abbrev Res (α : Type) := Except Halt α × St

def decErr : Decimal.Err → Halt
  | .divZero => .rt .decDivZero
  | .overflow => .rt .decOverflow

def ofDec : Except Decimal.Err Int → Except Halt Val
  | .ok x => .ok (.dec x)
  | .error e => .error (decErr e)

def wrong {α : Type} (msg : String) : Except Halt α := .error (.wrong msg)

/-- `defn` をグローバルの閉包として引く（実装 `loadDefs`: 環境は空、名前つき）。 -/
def globalVal (P : Prog) (x : String) : Option Val :=
  (P.find? (fun d => d.name == x)).map fun d => .clo [] d.params d.body (some d.name)

def lookupVar (P : Prog) (env : Env) (x : String) : Option Val :=
  match assocGet env x with
  | some v => some v
  | none => globalVal P x

/-- 仮引数の束縛（同名なら後の引数が勝つ、実装の Map と同じ）。 -/
def bindParams (ps : List (String × Ty)) (args : List Val) : Env :=
  ((ps.map Prod.fst).zip args).reverse

/-- 非末尾位置の評価のあと、呼び出し深さを元に戻す（実装 `evalCore`）。 -/
def restoreDepth {α : Type} (st : St) (r : Res α) : Res α := (r.1, { r.2 with depth := st.depth })

/-- str-concat の引数をつなぐ（すべて string でなければ型の誤り）。 -/
def concatStrs : List Val → Except Halt String
  | [] => .ok ""
  | .str t :: rest => (concatStrs rest).map (t ++ ·)
  | _ :: _ => wrong "str-concat の引数は string"

/-- 高階でない組み込み関数（実装 `applyBuiltin` の該当部分）。 -/
def prim1 (M : Model) : Prim → List Val → Except Halt Val
  | .add, [.dec a, .dec b] => ofDec (Decimal.add a b)
  | .sub, [.dec a, .dec b] => ofDec (Decimal.sub a b)
  | .mul, [.dec a, .dec b] => ofDec (Decimal.mul a b)
  | .div, [.dec a, .dec b] => ofDec (Decimal.div a b)
  | .lt, [.dec a, .dec b] => .ok (.bool (decide (a < b)))
  | .gt, [.dec a, .dec b] => .ok (.bool (decide (a > b)))
  | .le, [.dec a, .dec b] => .ok (.bool (decide (a ≤ b)))
  | .ge, [.dec a, .dec b] => .ok (.bool (decide (a ≥ b)))
  | .add, [.num a, .num b] => .ok (.num (a + b))
  | .sub, [.num a, .num b] => .ok (.num (a - b))
  | .mul, [.num a, .num b] => .ok (.num (a * b))
  | .div, [.num a, .num b] => .ok (.num (a / b))
  | .lt, [.num a, .num b] => .ok (.bool (decide (a < b)))
  | .gt, [.num a, .num b] => .ok (.bool (decide (a > b)))
  | .le, [.num a, .num b] => .ok (.bool (decide (a ≤ b)))
  | .ge, [.num a, .num b] => .ok (.bool (decide (a ≥ b)))
  | .eq, [a, b] => .ok (.bool (valEq M a b))
  | .mod, [.num a, .num b] => .ok (.num (M.numMod a b))
  | .abs, [.num a] => .ok (.num a.abs)
  | .min, [.num a, .num b] =>
    .ok (.num (if a.isNaN then b else if b.isNaN then a else if a < b then a else b))
  | .max, [.num a, .num b] =>
    .ok (.num (if a.isNaN then b else if b.isNaN then a else if a > b then a else b))
  | .not, [.bool b] => .ok (.bool !b)
  | .str, [v] => .ok (.str (valPrint M v))
  | .strConcat, args =>
    (concatStrs args).map Val.str
  | .strSlice, [.str s, .num i, .num j] =>
    let cs := s.toList
    let (a, b) := sliceBounds cs.length i j
    .ok (.str (String.ofList (listSlice cs a b)))
  | .len, [.str s] => .ok (.num (Float.ofNat s.length))
  | .contains, [.str s, .str t] => .ok (.bool (containsSub s.toList t.toList))
  | .split, [.str s, .str t] => .ok (.arr ((splitStr s t).map Val.str))
  | .array, args => .ok (.arr args)
  | .nth, [.arr xs, .num i] =>
    if 0.0 ≤ i && i < Float.ofNat xs.length && i == i.floor then
      .ok (xs.getD i.toUInt64.toNat .nil)
    else .ok .nil
  | .count, [.arr xs] => .ok (.num (Float.ofNat xs.length))
  | .slice, [.arr xs, .num i, .num j] =>
    let (a, b) := sliceBounds xs.length i j
    .ok (.arr (listSlice xs a b))
  | .push, [.arr xs, v] => .ok (.arr (xs ++ [v]))
  | .concat, [.arr xs, .arr ys] => .ok (.arr (xs ++ ys))
  | .ok, [v] => .ok (.ok v)
  | .err, [v] => .ok (.err v)
  | .toDec, [.num x] =>
    match M.toDec x with
    | some d => if Decimal.inRange d then .ok (.dec d) else .error (.rt .decOverflow)
    | none => .error (.rt .decOverflow)
  | .toNum, [.dec d] => .ok (.num (M.toNum d))
  | _, _ => wrong "組み込み関数の引数の型または数が合いません"

/-- find / any? / all? の区別。 -/
inductive Search where
  | find | any | all

mutual
/-- パターン照合（実装 `matchValue`）。成功なら束縛を先頭に足した環境。 -/
def matchPat (M : Model) : Pat → Val → Env → Option Env
  | .wild, _, bs => some bs
  | .var x, v, bs => some ((x, v) :: bs)
  | .lit l, v, bs => if valEq M l.toVal v then some bs else none
  | .or alts, v, bs => (matchOr M alts v).map (· ++ bs)
  | .obj fs, .obj o, bs => matchObj M fs o bs
  | .obj _, _, _ => none
  | .arr ps, .arr vs, bs => if ps.length == vs.length then matchArr M ps vs bs else none
  | .arr _, _, _ => none

def matchOr (M : Model) : List Pat → Val → Option Env
  | [], _ => none
  | p :: ps, v =>
    match matchPat M p v [] with
    | some bs => some bs
    | none => matchOr M ps v

def matchObj (M : Model) : List (String × Pat) → List (String × Val) → Env → Option Env
  | [], _, bs => some bs
  | (k, p) :: rest, o, bs =>
    match assocGet o k with
    | some v => (matchPat M p v bs).bind (matchObj M rest o)
    | none => none

def matchArr (M : Model) : List Pat → List Val → Env → Option Env
  | p :: ps, v :: vs, bs => (matchPat M p v bs).bind (matchArr M ps vs)
  | _, _, bs => some bs
end

/-- 最初に合うアーム。 -/
def findArm (M : Model) : List (Pat × Expr) → Val → Option (Expr × Env)
  | [], _ => none
  | (p, body) :: rest, v =>
    match matchPat M p v [] with
    | some bs => some (body, bs)
    | none => findArm M rest v

mutual
/-- 式の評価。`entered` は名前つき関数本体の末尾位置にいるか（§8.5）。 -/
def eval (M : Model) (P : Prog) : Nat → Env → St → Bool → Expr → Res Val
  | 0, _, st, _, _ => (.error .timeout, st)
  | n + 1, env, st, entered, e =>
    match e with
    | .lit l => (.ok l.toVal, st)
    | .var x =>
      match lookupVar P env x with
      | some v => (.ok v, st)
      | none => (wrong s!"未束縛のシンボル '{x}'", st)
    | .prim p => (.ok (.prim p), st)
    | .lam ps _ body _ => (.ok (.clo env ps body none), st)
    | .app f args =>
      match restoreDepth st (eval M P n env st false f) with
      | (.error h, s1) => (.error h, s1)
      | (.ok fv, s1) =>
        match evalList M P n env s1 args with
        | (.error h, s2) => (.error h, s2)
        | (.ok argv, s2) =>
          match fv with
          | .clo cenv ps body name =>
            if ps.length != argv.length then (wrong "引数の数が一致しません", s2)
            else
              let counts := name.isSome && !entered
              if counts && s2.depth + 1 > maxCallDepth then (.error (.rt .depthExceeded), s2)
              else
                let s3 := if counts then { s2 with depth := s2.depth + 1 } else s2
                eval M P n (bindParams ps argv ++ cenv) s3 (entered || name.isSome) body
          | other => apply M P n other argv s2
    | .let_ x rhs body =>
      match restoreDepth st (eval M P n env st false rhs) with
      | (.error h, s1) => (.error h, s1)
      | (.ok v, s1) => eval M P n ((x, v) :: env) s1 entered body
    | .ite c t el =>
      match restoreDepth st (eval M P n env st false c) with
      | (.error h, s1) => (.error h, s1)
      | (.ok (.bool true), s1) => eval M P n env s1 entered t
      | (.ok (.bool false), s1) => eval M P n env s1 entered el
      | (.ok _, s1) => (wrong "if の条件が bool ではありません", s1)
    | .match_ s arms =>
      match restoreDepth st (eval M P n env st false s) with
      | (.error h, s1) => (.error h, s1)
      | (.ok sv, s1) =>
        match findArm M arms sv with
        | some (body, bs) => eval M P n (bs ++ env) s1 entered body
        | none => (wrong "match がどのアームにも合致しません", s1)
    | .obj fs =>
      match evalList M P n env st (fs.map Prod.snd) with
      | (.error h, s1) => (.error h, s1)
      | (.ok vs, s1) => (.ok (.obj (objOf ((fs.map Prod.fst).zip vs))), s1)
    | .field o name =>
      match restoreDepth st (eval M P n env st false o) with
      | (.error h, s1) => (.error h, s1)
      | (.ok (.obj fs), s1) =>
        match assocGet fs name with
        | some v => (.ok v, s1)
        | none => (wrong s!"フィールド '{name}' がありません", s1)
      | (.ok _, s1) => (wrong "obj 以外からフィールドを取り出しました", s1)
    | .effectCall host eff args =>
      match lookupVar P env host with
      | some (.obj fs) =>
        match assocGet fs eff with
        | some handler =>
          match evalList M P n env st args with
          | (.error h, s1) => (.error h, s1)
          | (.ok argv, s1) => apply M P n handler argv s1
        | none => (wrong s!"host にエフェクト '{eff}' のハンドラがありません", st)
      | some _ => (wrong "host が obj ではありません", st)
      | none => (wrong "host が束縛されていません", st)
    | .do_ binds body =>
      match evalDo M P n env [] st binds with
      | (.error h, s1) => (.error h, s1)
      | (.ok (.inl early), s1) => (.ok early, s1)
      | (.ok (.inr vars), s1) => eval M P n (vars ++ env) s1 entered body

/-- 引数列を左から右へ（各要素は非末尾位置）。 -/
def evalList (M : Model) (P : Prog) : Nat → Env → St → List Expr → Res (List Val)
  | 0, _, st, _ => (.error .timeout, st)
  | _ + 1, _, st, [] => (.ok [], st)
  | n + 1, env, st, e :: es =>
    match restoreDepth st (eval M P n env st false e) with
    | (.error h, s1) => (.error h, s1)
    | (.ok v, s1) =>
      match evalList M P n env s1 es with
      | (.error h, s2) => (.error h, s2)
      | (.ok vs, s2) => (.ok (v :: vs), s2)

/-- do の束縛（§8.4）。`inl v` は Err による早期リターン、`inr vars` は束縛を終えた環境。
    Ok の中身を束縛し、Result でない値（do-io のエフェクト結果）はそのまま束縛する（実装と同じ）。 -/
def evalDo (M : Model) (P : Prog) : Nat → Env → Env → St → List (Option String × Expr) → Res (Val ⊕ Env)
  | 0, _, _, st, _ => (.error .timeout, st)
  | _ + 1, _, vars, st, [] => (.ok (.inr vars), st)
  | n + 1, env, vars, st, (nm, e) :: rest =>
    match restoreDepth st (eval M P n (vars ++ env) st false e) with
    | (.error h, s1) => (.error h, s1)
    | (.ok v@(.err _), s1) => (.ok (.inl v), s1)
    | (.ok v, s1) =>
      let bound := match v with
        | .ok inner => inner
        | other => other
      let vars' := match nm with
        | some x => (x, bound) :: vars
        | none => vars
      evalDo M P n env vars' s1 rest

/-- 関数値の適用（実装 `apply`。組み込み関数・host ハンドラ・閉包）。 -/
def apply (M : Model) (P : Prog) : Nat → Val → List Val → St → Res Val
  | 0, _, _, st => (.error .timeout, st)
  | n + 1, f, args, st =>
    match f with
    | .prim p => applyPrim M P n p args st
    | .hostFn eff d => (.ok d, { st with log := st.log ++ [(eff, args)] })
    | .clo cenv ps body name =>
      if ps.length != args.length then (wrong "引数の数が一致しません", st)
      else if name.isSome && st.depth + 1 > maxCallDepth then (.error (.rt .depthExceeded), st)
      else
        let st0 := if name.isSome then { st with depth := st.depth + 1 } else st
        restoreDepth st (eval M P n (bindParams ps args ++ cenv) st0 false body)
    | _ => (wrong "関数ではない値を呼び出しました", st)

/-- 組み込み関数の適用（高階のものはここで閉包を呼ぶ）。 -/
def applyPrim (M : Model) (P : Prog) : Nat → Prim → List Val → St → Res Val
  | 0, _, _, st => (.error .timeout, st)
  | n + 1, p, args, st =>
    match p, args with
    | .map, [.arr xs, f] =>
      match mapVals M P n f xs st with
      | (.error h, s1) => (.error h, s1)
      | (.ok rs, s1) => (.ok (.arr rs), s1)
    | .filter, [.arr xs, f] =>
      match filterVals M P n f xs st with
      | (.error h, s1) => (.error h, s1)
      | (.ok rs, s1) => (.ok (.arr rs), s1)
    | .foldLeft, [.arr xs, init, f] => foldVals M P n f init xs st
    | .find, [.arr xs, f] => searchVals M P n .find f xs st
    | .any, [.arr xs, f] => searchVals M P n .any f xs st
    | .all, [.arr xs, f] => searchVals M P n .all f xs st
    | .bind, [.ok v, f] => apply M P n f [v] st
    | .bind, [other, _] => (.ok other, st)
    | .mapResult, [.ok v, f] =>
      match apply M P n f [v] st with
      | (.ok r, s1) => (.ok (.ok r), s1)
      | other => other
    | .mapResult, [other, _] => (.ok other, st)
    | .traverse, [.arr xs, f] => traverseVals M P n f xs [] st
    | .map, _ | .filter, _ | .foldLeft, _ | .find, _ | .any, _ | .all, _ | .traverse, _ =>
      (wrong "高階関数の引数の型または数が合いません", st)
    | q, as => (prim1 M q as, st)

def mapVals (M : Model) (P : Prog) : Nat → Val → List Val → St → Res (List Val)
  | 0, _, _, st => (.error .timeout, st)
  | _ + 1, _, [], st => (.ok [], st)
  | n + 1, f, x :: xs, st =>
    match apply M P n f [x] st with
    | (.error h, s1) => (.error h, s1)
    | (.ok r, s1) =>
      match mapVals M P n f xs s1 with
      | (.error h, s2) => (.error h, s2)
      | (.ok rs, s2) => (.ok (r :: rs), s2)

def filterVals (M : Model) (P : Prog) : Nat → Val → List Val → St → Res (List Val)
  | 0, _, _, st => (.error .timeout, st)
  | _ + 1, _, [], st => (.ok [], st)
  | n + 1, f, x :: xs, st =>
    match apply M P n f [x] st with
    | (.error h, s1) => (.error h, s1)
    | (.ok (.bool b), s1) =>
      match filterVals M P n f xs s1 with
      | (.error h, s2) => (.error h, s2)
      | (.ok rs, s2) => (.ok (if b then x :: rs else rs), s2)
    | (.ok _, s1) => (wrong "filter の述語が bool を返しません", s1)

def foldVals (M : Model) (P : Prog) : Nat → Val → Val → List Val → St → Res Val
  | 0, _, _, _, st => (.error .timeout, st)
  | _ + 1, _, acc, [], st => (.ok acc, st)
  | n + 1, f, acc, x :: xs, st =>
    match apply M P n f [acc, x] st with
    | (.error h, s1) => (.error h, s1)
    | (.ok v, s1) => foldVals M P n f v xs s1

def searchVals (M : Model) (P : Prog) : Nat → Search → Val → List Val → St → Res Val
  | 0, _, _, _, st => (.error .timeout, st)
  | _ + 1, k, _, [], st =>
    (.ok (match k with | .find => .nil | .any => .bool false | .all => .bool true), st)
  | n + 1, k, f, x :: xs, st =>
    match apply M P n f [x] st with
    | (.error h, s1) => (.error h, s1)
    | (.ok (.bool b), s1) =>
      match k, b with
      | .find, true => (.ok x, s1)
      | .any, true => (.ok (.bool true), s1)
      | .all, false => (.ok (.bool false), s1)
      | _, _ => searchVals M P n k f xs s1
    | (.ok _, s1) => (wrong "述語が bool を返しません", s1)

/-- traverse: Err で止まり、Ok の中身を集める（Result でない値はそのまま集める、実装と同じ）。 -/
def traverseVals (M : Model) (P : Prog) : Nat → Val → List Val → List Val → St → Res Val
  | 0, _, _, _, st => (.error .timeout, st)
  | _ + 1, _, [], acc, st => (.ok (.ok (.arr acc.reverse)), st)
  | n + 1, f, x :: xs, acc, st =>
    match apply M P n f [x] st with
    | (.error h, s1) => (.error h, s1)
    | (.ok r@(.err _), s1) => (.ok r, s1)
    | (.ok (.ok v), s1) => traverseVals M P n f xs (v :: acc) s1
    | (.ok other, s1) => traverseVals M P n f xs (other :: acc) s1
end

/-- 最上位からの評価（深さ 0、末尾位置の外）。 -/
def run (M : Model) (P : Prog) (fuel : Nat) (e : Expr) : Res Val :=
  eval M P fuel [] {} false e

end UmeLisp
