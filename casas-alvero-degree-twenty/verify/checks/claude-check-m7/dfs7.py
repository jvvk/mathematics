"""Check 15, first order: lowest-form search on E = f(1)/19 for the 131 sets with r = min J in {7,8,9}, m = 7.
Port of claude-check-p8/s1b.py. Leaves where the lowest form vanishes with all arguments assigned are 'higher' (need lifting).
Claude 2026-12-12."""
import json, sys, pickle
from math import lcm
from itertools import product
import flint
from engine import *
m = 7
D = json.load(open("sieve7.json")); LAB = [(c0, tuple(s)) for c0, s in D["labels"]]
KEPT = [(tuple(J), r) for J, r in D["kept"] if J and r == min(J) and r in (7, 8, 9)]
assert len(KEPT) == 131
def field_for(Hc, u_poly=None):
    """Smallest field (as F19^N) containing a root u of u_poly and all roots of H(z;u). Hc(u) -> coeff list."""
    N = 1 if u_poly is None else len(u_poly) - 1
    while True:
        Fl = Field(N)
        u = None if u_poly is None else Fl.roots(u_poly)[0][0]
        Hp = Fl.poly(Hc(u)); fac = Hp.factor()[1]
        need = lcm(*[g.degree() for g, e in fac])
        if need == 1: return Fl, u, Hp.roots()
        N *= need
def labels_ok(zeros, classes, labs):
    for c0, s in labs:
        if any(s[i - m] != 0 for i in zeros): continue
        if any(len({s[i - m] for i in cl}) > 1 for cl in classes): continue
        return True
    return False
def substitute(V, E, zeros, rep):
    out = {}
    for mono, v in E.items():
        if any(mono[n] and V[n] in zeros for n in range(len(V))): continue
        m2 = [0] * len(V)
        for n, e in enumerate(mono):
            if e: m2[V.index(rep.get(V[n], V[n]))] += e
        m2 = tuple(m2); out[m2] = (out.get(m2, 0) + v) % P
    return {mm: v for mm, v in out.items() if v}
def run(J, r, Fl, roots, start, first_free):
    V, E = Epoly(J, m); Eint, B = Eint_const(J, m); t_den = 19 - r
    labs = [(c0, s) for c0, s in LAB if all(s[i - m] == c0 for i in J)]
    F = Fl.F; R = [F(0)] + [x for x, e in roots]; simple = {x for x, e in roots if e == 1}
    zero_simple = True   # H(0) != 0 in all three groups (checked below), so label 0 means exact zero
    st = {"dead": 0, "const": 0, "higher": []}
    def node(assign):
        zeros = {i for i, z in assign.items() if z == 0}
        classes = {}
        for i, z in assign.items():
            if z != 0 and z in simple: classes.setdefault(z, []).append(i)
        rep = {i: cl[0] for cl in classes.values() for i in cl}
        if not labels_ok(zeros, [cl for cl in classes.values() if len(cl) > 1], labs): return
        E2 = substitute(V, E, zeros, rep)
        nonconst = {mm: v for mm, v in E2.items() if sum(mm)}
        if not nonconst:
            assert Eint % 19 != 0, ("19E has valuation > 1", J); st["const"] += 1; return
        d = min(sum(mm) for mm in nonconst)
        Pd = {mm: v for mm, v in nonconst.items() if sum(mm) == d}
        args = sorted({V[n] for mm in Pd for n in range(len(V)) if mm[n]})
        new = [i for i in args if i not in assign]
        def ev(a):
            tot = F(0)
            for mm, v in Pd.items():
                term = F(v)
                for n, e in enumerate(mm):
                    if e: term *= a[V[n]] ** e
                tot += term
            return tot
        if not new:
            if ev(assign) != 0: st["dead"] += 1; return
            st["higher"].append((d, {k: v for k, v in assign.items()})); return
        assert d < t_den, (J, d)
        ff = first_free and all(z == 0 for z in assign.values())
        doms = [[F(0), F(1)] if (ff and n == 0) else R for n in range(len(new))]
        for vals in product(*doms):
            a = dict(assign); a.update(zip(new, vals))
            if ev(a) == 0: node(a)
    node(start)
    return st
out = []
groups = {}
Fl7, _, R7 = field_for(lambda u: [1] + [0] * 11 + [-1]); groups[7] = [(Fl7, None, R7)]
Fl8, _, R8 = field_for(lambda u: [8, -1] + [0] * 10 + [-7]); groups[8] = [(Fl8, None, R8)]
R19 = flint.fmpz_mod_poly_ctx(19)
uH = R19([0, -9, -1, -2] + [0] * 9 + [4, 8])
groups[9] = []
for g, e in uH.factor()[1]:
    up = [int(c) for c in g.coeffs()]
    Fl, u, Rr = field_for(lambda u: [-u - 9, -7 * u, 5] + [0] * 9 + [8 * u + 4], up)
    groups[9].append((Fl, u, Rr))
    print("r=9 orbit deg", g.degree(), "field degree", Fl.k, "u =", u, "H(0) =", -u - 9, "mults", sorted(e for _, e in Rr)); sys.stdout.flush()
for r in (7, 8):
    Fl, _, Rr = groups[r][0]
    print("r =", r, "field degree", Fl.k, "roots", len(Rr), "mults", sorted(e for _, e in Rr))
tot = {}
for J, r in KEPT:
    for Fl, u, Rr in groups[r]:
        F = Fl.F
        start = {} if r == 7 else ({7: F(1)} if r == 8 else {7: F(1), 8: u})
        if r == 9 and u == 0: start = {7: F(1), 8: F(0)}
        st = run(J, r, Fl, Rr, start, r == 7)
        tot[r] = tot.get(r, 0) + 1
        for d, a in st["higher"]:
            out.append((J, r, None if u is None else str(u), d, {k: str(v) for k, v in a.items()}))
            print("higher", J, "r", r, "u", u, "d", d, {k: str(v) for k, v in sorted(a.items())})
        sys.stdout.flush()
print("calls:", tot, "higher leaves:", len(out))
json.dump(out, open("dfs7_higher.json", "w"))
