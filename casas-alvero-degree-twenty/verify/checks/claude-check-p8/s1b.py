"""PROOF8 Section 1, groups r = 8, 9: lowest-degree elimination (Claude's own search). 2026-12-12."""
import json, sys
from itertools import product
from p8engine import *
D = json.load(open("s1.json")); LAB = [(c0, tuple(s)) for c0, s in D["labels"]]
KEPT = [(tuple(J), r) for J, r in D["kept"]]
for i in range(8, 19): pass
print("A_i mod 19:", {i: A[i] % 19 for i in A}, " A9-12A8 mod 19:", (A[9] - 12 * A[8]) % 19)
H8 = [1] + [0] * 10 + [-1]                       # 1 - z^11
H9 = [12, 5] + [0] * 9 + [-17]                   # 12 + 5z - 17 z^11
# derive H9 from first principles: g(qz)/(19 q b9) reduces to -12 A8 + A9 z + kappa z^11, kappa fixed by H(1) = 0
h9 = [(-12 * A[8]) % 19, A[9] % 19] + [0] * 9; h9.append((-sum(h9)) % 19)
assert [c % 19 for c in H9] == h9, (h9, [c % 19 for c in H9])
for name, H in (("r=8", H8), ("r=9", H9)): print(name, "splitting degree", split_degree(H))
FLD = {8: Field(10), 9: Field(split_degree(H9))}
ROOTS = {}
for r, H in ((8, H8), (9, H9)):
    rt = FLD[r].roots(H); ROOTS[r] = rt
    print("r =", r, "roots:", len(rt), "multiplicities:", sorted(e for _, e in rt), "deg check", sum(e for _, e in rt))
    assert sum(e for _, e in rt) == 11
F9 = FLD[9].F; dbl9 = [x for x, e in ROOTS[9] if e > 1]; print("r=9 double roots:", dbl9)

def labels_ok(J, zeros, classes, labs):
    for c0, s in labs:
        if any(s[i - 8] != 0 for i in zeros): continue
        if any(len({s[i - 8] for i in cl}) > 1 for cl in classes): continue
        return True
    return False

def substitute(V, E, zeros, rep):
    out = {}
    for m, v in E.items():
        if any(m[n] and V[n] in zeros for n in range(len(V))): continue
        m2 = [0] * len(V)
        for n, e in enumerate(m):
            if e: m2[V.index(rep.get(V[n], V[n]))] += e
        m2 = tuple(m2); out[m2] = (out.get(m2, 0) + v) % P
    return {m: v for m, v in out.items() if v}

def run(J, r):
    V, E = Epoly(J); Eint, B = Eint_const(J); t_den = 19 - r
    labs = [(c0, s) for c0, s in LAB if all(s[i - 8] == c0 for i in J)]
    F = FLD[r].F; R = [F(0)] + [x for x, e in ROOTS[r]]; simple = {x for x, e in ROOTS[r] if e == 1}
    stats = {"leaves": 0, "higher": []}
    def node(assign):
        zeros = {i for i, z in assign.items() if z == 0}
        classes = {}
        for i, z in assign.items():
            if z != 0 and z in simple: classes.setdefault(z, []).append(i)
        rep = {i: cl[0] for cl in classes.values() for i in cl}
        if not labels_ok(J, zeros, [cl for cl in classes.values() if len(cl) > 1], labs): return
        E2 = substitute(V, E, zeros, rep)
        nonconst = {m: v for m, v in E2.items() if sum(m)}
        if not nonconst:
            assert Eint % 19 != 0, ("19E has valuation > 1", J); stats["leaves"] += 1; return
        d = min(sum(m) for m in nonconst); assert d < t_den, (J, d)
        Pd = {m: v for m, v in nonconst.items() if sum(m) == d}
        args = sorted({V[n] for m in Pd for n in range(len(V)) if m[n]})
        new = [i for i in args if i not in assign]
        def ev(a):
            tot = F(0)
            for m, v in Pd.items():
                term = F(v)
                for n, e in enumerate(m):
                    if e: term *= a[V[n]] ** e
                tot += term
            return tot
        if not new:
            if ev(assign) != 0: stats["leaves"] += 1; return
            stats["higher"].append((d, dict(assign))); return
        first_free = (r == 8 and all(z == 0 for z in assign.values()))
        doms = [[F(0), F(1)] if (first_free and n == 0) else R for n in range(len(new))]
        for vals in product(*doms):
            a = dict(assign); a.update(zip(new, vals))
            if ev(a) == 0: node(a)
    node({} if r == 8 else {8: F(1)})
    return stats

tot = {}
for J, r in KEPT:
    if r not in (8, 9): continue
    st = run(J, r)
    tot[r] = tot.get(r, 0) + 1
    for d, a in st["higher"]:
        print("higher", J, d, {i: str(z) for i, z in sorted(a.items())})
    sys.stdout.flush()
print("sets processed:", tot)
