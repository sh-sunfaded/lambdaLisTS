#!/usr/bin/env python3
"""ステージ7: 差分テスト用のランダムな UmeLisp プログラムを生成する（型検査は通らなくてもよい）。
使い方: python3 gen.py OUTDIR FILES EXAMPLES SEED"""
import random, sys, os

NUMS = ["0", "-0", "1", "-1", "2", "3", "0.1", "0.5", "-2.5", "7", "10", "1e21", "1e-7", "123.456",
        "9007199254740993", "1.5e300", "(/ 1 0)", "(/ 0 0)", "(- 0 (/ 1 0))", "1e16", "0.30000000000000004"]
DECS = ["0.00d", "1.50d", "-2.25d", "0.000000000000000001d", "99999999999999999999.999999999999999999d",
        "-99999999999999999999.999999999999999999d", "3.00d", "0.10d", "170141183460469.231731687303715884d", "7.00d"]
STRS = ['""', '"a"', '"abc"', '"a😀b"', '"こんにちは"', '"a,b,,c"', '","', '"😀😀"', '"\\u3042"', '"x y"']

class G:
    def __init__(s, r): s.r = r; s.n = 0
    def fresh(s): s.n += 1; return f"v{s.n}"
    def pick(s, xs): return s.r.choice(xs)
    def num(s, d, env):
        r = s.r
        if d <= 0 or r.random() < 0.25:
            vs = [x for x, t in env if t == "N"]
            if vs and r.random() < 0.5: return s.pick(vs)
            return s.pick(NUMS)
        k = r.randrange(16)
        if k < 5: return f"({s.pick(['+','-','*','/','mod'])} {s.num(d-1,env)} {s.num(d-1,env)})"
        if k == 5: return f"({s.pick(['min','max'])} {s.num(d-1,env)} {s.num(d-1,env)})"
        if k == 6: return f"(abs {s.num(d-1,env)})"
        if k == 7: return f"(len {s.str_(d-1,env)})"
        if k == 8: return f"(count {s.arr(d-1,env)})"
        if k == 9: return f"(to-num {s.dec(d-1,env)})"
        if k == 10: return f"(if {s.bool_(d-1,env)} {s.num(d-1,env)} {s.num(d-1,env)})"
        if k == 11:
            x = s.fresh(); return f"(let [{x} {s.num(d-1,env)}] {s.num(d-1,env+[(x,'N')])})"
        if k == 12:
            x, y = s.fresh(), s.fresh()
            return f"(fold-left {s.arr(d-1,env)} {s.num(d-1,env)} (fn ({x} : number) ({y} : number) : number {s.num(d-1,env+[(x,'N'),(y,'N')])}))"
        if k == 13:
            a, b = s.fresh(), s.fresh()
            return (f"(match {s.obj(d-1,env)} [(obj (a {a}) (b \"k\")) {s.num(d-1,env+[(a,'N')])}]"
                    f" [(obj (a {b})) (- 0 {b})])")
        if k == 14:
            a, b = s.fresh(), s.fresh()
            return f"(match {s.arr(d-1,env)} [(Array) 0] [(Array {a}) {a}] [(Array {a} {b}) (+ {a} {b})] [_ -1])"
        return f"(sum-to {s.pick(['0','1','5','10','100','3.5','-1'])})"
    def dec(s, d, env):
        r = s.r
        if d <= 0 or r.random() < 0.3: return s.pick(DECS)
        k = r.randrange(5)
        if k < 4: return f"({s.pick(['+','-','*','/'])} {s.dec(d-1,env)} {s.dec(d-1,env)})"
        return f"(if {s.bool_(d-1,env)} {s.dec(d-1,env)} {s.dec(d-1,env)})"
    def str_(s, d, env):
        r = s.r
        if d <= 0 or r.random() < 0.3: return s.pick(STRS)
        k = r.randrange(6)
        if k == 0: return f"(str-concat {s.str_(d-1,env)} {s.str_(d-1,env)})"
        if k == 1: return f"(str-slice {s.str_(d-1,env)} {s.num(d-1,env)} {s.num(d-1,env)})"
        if k == 2: return f"(str {s.any_(d-1,env)})"
        if k == 3: return f"(if {s.bool_(d-1,env)} {s.str_(d-1,env)} {s.str_(d-1,env)})"
        if k == 4: return f"(match {s.str_(d-1,env)} [\"a\" \"A\"] [(or \"abc\" \"\") \"E\"] [_ \"z\"])"
        return f"(fold-left (split {s.str_(d-1,env)} {s.str_(0,env)}) \"\" (fn (p : string) (q : string) : string (str-concat p q)))"
    def bool_(s, d, env):
        r = s.r
        if d <= 0 or r.random() < 0.25: return s.pick(["true", "false"])
        k = r.randrange(7)
        if k == 0: return f"({s.pick(['<','>','<=','>='])} {s.num(d-1,env)} {s.num(d-1,env)})"
        if k == 1: return f"({s.pick(['<','>','<=','>='])} {s.dec(d-1,env)} {s.dec(d-1,env)})"
        if k == 2:
            g = s.pick([s.num, s.dec, s.str_, s.bool_, s.arr, s.obj, s.res])
            return f"(= {g(d-1,env)} {g(d-1,env)})"
        if k == 3: return f"(not {s.bool_(d-1,env)})"
        if k == 4: return f"(contains? {s.str_(d-1,env)} {s.str_(d-1,env)})"
        if k == 5:
            x = s.fresh(); return f"({s.pick(['any?','all?'])} {s.arr(d-1,env)} (fn ({x} : number) : bool (< {x} {s.num(d-1,env)})))"
        return f"({s.pick(['and','or'])} {s.bool_(d-1,env)} {s.bool_(d-1,env)})"
    def arr(s, d, env):
        r = s.r
        if d <= 0 or r.random() < 0.25:
            return "(array " + " ".join(s.num(0, env) for _ in range(r.randrange(4))) + ")"
        k = r.randrange(7)
        x = s.fresh()
        if k == 0: return "(array " + " ".join(s.num(d-1, env) for _ in range(r.randrange(4))) + ")"
        if k == 1: return f"(map {s.arr(d-1,env)} (fn ({x} : number) : number {s.num(d-1,env+[(x,'N')])}))"
        if k == 2: return f"(filter {s.arr(d-1,env)} (fn ({x} : number) : bool (> {x} {s.num(d-1,env)})))"
        if k == 3: return f"(push {s.arr(d-1,env)} {s.num(d-1,env)})"
        if k == 4: return f"(concat {s.arr(d-1,env)} {s.arr(d-1,env)})"
        if k == 5: return f"(slice {s.arr(d-1,env)} {s.num(d-1,env)} {s.num(d-1,env)})"
        return f"(range-to {s.pick(['0','3','4.5','-2'])})"
    def obj(s, d, env):
        if s.r.random() < 0.5: return f"(obj (a {s.num(d-1,env)}) (b \"k\"))"
        return f"(obj (a {s.num(d-1,env)}) (b {s.str_(d-1,env)}))"
    def res(s, d, env):
        r = s.r
        k = r.randrange(6)
        x = s.fresh()
        if d <= 0 or k == 0: return s.pick([f"(ok {s.num(0,env)})", f"(err {s.str_(0,env)})"])
        if k == 1: return f"(map-result {s.res(d-1,env)} (fn ({x} : number) : number {s.num(d-1,env+[(x,'N')])}))"
        if k == 2: return f"(bind {s.res(d-1,env)} (fn ({x} : number) : (Result number string) {s.res(d-1,env+[(x,'N')])}))"
        if k == 3: return f"(traverse {s.arr(d-1,env)} (fn ({x} : number) : (Result number string) (if (> {x} 2) (err \"big\") (ok (* {x} 2)))))"
        if k == 4:
            y = s.fresh()
            return f"(do [{x} {s.res(d-1,env)}] [{y} {s.res(d-1,env+[(x,'N')])}] (ok (+ {x} {y})))"
        return f"(ok (match (find {s.arr(d-1,env)} (fn ({x} : number) : bool (> {x} 1))) [nil -1] [{x} {x}]))"
    def any_(s, d, env):
        return s.pick([s.num, s.dec, s.str_, s.bool_, s.arr, s.obj, s.res])(d, env)

PRE = """(defn sum-to (n : number) : number (if (< n 1) 0 (+ n (sum-to (- n 1)))))
(defn range-to (n : number) : (Array number) (if (< n 1) (array) (push (range-to (- n 1)) n)))
"""

def main():
    out, files, exs, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    os.makedirs(out, exist_ok=True)
    r = random.Random(seed)
    for f in range(files):
        g = G(r)
        lines = [PRE]
        for _ in range(exs):
            e = g.any_(r.randrange(1, 6), [])
            lines.append(f"(example {e} => {e})")
        open(os.path.join(out, f"g{f:03d}.ume"), "w").write("\n".join(lines) + "\n")

main()
