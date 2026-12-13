"""Check 16 (Claude 2026-12-13): the 8 sets with r = min J = 10, pivot 7 (pivots 8, 9 and d > t excluded in
low7_r10.out / inner endpoint 9 in low7.py 9). For each prime component of the (u, v) = (x8, x9) system (comp16.out):
a point over F19^k0, the splitting field of H, the lowest-form search of E (exact zeros, simple-root identifications,
5-adic labels incl. y7, y8, y9 not all 0), then lift7.run_leaf on every 'higher' leaf (Newton in F[[q]], q = y7).
Progress: check16_progress.jsonl (one line per component and set)."""

import json
import os
import sys
import time
from itertools import product
from math import lcm

import flint
import sympy as sp

from engine import Eint_const, Epoly, Field
from lift7 import LAB, Eng, labels_ok, run_leaf
from low7 import Hpoly, X, z

P = 19
m = 7
r = 10
LABF = [(c0, s) for c0, s in LAB if not (s[0] == 0 and s[1] == 0 and s[2] == 0)]
SETS = [
    (10, 11),
    (10, 12),
    (10, 11, 12, 16, 18),
    (10, 11, 13, 17, 18),
    (10, 12, 13, 16, 17),
    (10, 12, 13, 17, 18),
    (10, 11, 12, 13, 16, 17),
    (10, 11, 13, 14, 16, 18),
]
kept = {tuple(J): rr for J, rr in json.load(open("sieve7.json"))["kept"]}
assert all(kept[J] == 10 for J in SETS)
h, D, a = Hpoly(10, {7: sp.Integer(1), 8: X[8], 9: X[9]})
H = sp.expand(h - D * z**12)
Hc = [sp.Poly(H, z).coeff_monomial(z**i) for i in range(13)]
u_, v_ = X[8], X[9]


def comps():
    out = open("comp16.out").read()
    res = []
    for b in out.split("COMP\n")[1:]:
        lines = [l for l in b.splitlines() if not l.startswith("//")]
        gens = [
            sp.sympify(
                g.strip().rstrip(",").replace("^", "**"),
                locals={"x8": u_, "x9": v_, "w": sp.Symbol("w")},
            )
            for g in " ".join(lines[1:]).split(",")
        ]
        res.append((int(lines[0]), gens))
    return res


def ev(F, expr, sub):
    p = sp.Poly(expr, u_, v_)
    s = F(0)
    for (eu, evv), c in p.terms():
        s += F(int(c) % P) * sub[u_] ** eu * sub[v_] ** evv
    return s


def point(F, gens):
    """a point (u, v) over F of the lex-triangular component gens = [f(x8) or x8-c, g(x9, x8), w - ...]"""
    PR = flint.fq_default_poly_ctx(F)
    g8 = [g for g in gens if g.free_symbols <= {u_}][0]
    u0 = PR([F(int(c) % P) for c in sp.Poly(g8, u_).all_coeffs()[::-1]]).roots()[0][0]
    g9 = [
        g for g in gens if v_ in g.free_symbols and sp.Symbol("w") not in g.free_symbols
    ][0]
    pv = sp.Poly(g9, v_)
    cs = []
    for k in range(pv.degree() + 1):
        cs.append(ev(F, pv.coeff_monomial(v_**k), {u_: u0, v_: F(0)}))
    roots = PR(cs).roots()
    return u0, roots[0][0]


def search(J, F, Hv, low):
    V, E = Epoly(J, m)
    Eint, B = Eint_const(J, m)
    tden = 19 - r
    labs = [(c0, s) for c0, s in LABF if all(s[i - m] == c0 for i in J)]
    PR = flint.fq_default_poly_ctx(F)
    Hp = PR(Hv)
    rts = Hp.roots()
    assert sum(e for _, e in rts) == 12 and Hp(F(0)) != 0
    R = [F(0)] + [x for x, e in rts]
    simple = {x for x, e in rts if e == 1}
    leaves = []
    nodes = [0]

    def node(assign):
        nodes[0] += 1
        zeros = {i for i, x in assign.items() if x == 0}
        classes = {}
        for i, x in assign.items():
            if x in simple:
                classes.setdefault(x, []).append(i)
        cls = [c for c in classes.values() if len(c) > 1]
        if not labels_ok(zeros, cls, labs):
            return
        rep = {i: c[0] for c in cls for i in c}
        E2 = {}
        for mm, val in E.items():
            if any(mm[n] and V[n] in zeros for n in range(len(V))):
                continue
            m2 = [0] * len(V)
            for n, e in enumerate(mm):
                if e:
                    m2[V.index(rep.get(V[n], V[n]))] += e
            m2 = tuple(m2)
            E2[m2] = (E2.get(m2, 0) + val) % P
        E2 = {mm: c for mm, c in E2.items() if c and sum(mm)}
        if not E2:
            assert Eint % 19 != 0
            return
        d = min(sum(mm) for mm in E2)
        assert d < tden
        Pd = {mm: c for mm, c in E2.items() if sum(mm) == d}
        args = sorted({V[n] for mm in Pd for n in range(len(V)) if mm[n]})
        new = [i for i in args if i not in assign]

        def evl(aa):
            tot = F(0)
            for mm, c in Pd.items():
                t = F(c)
                for n, e in enumerate(mm):
                    if e:
                        t *= aa[V[n]] ** e
                tot += t
            return tot

        if not new:
            if evl(assign) == 0:
                leaves.append((d, dict(assign)))
            return
        for vals in product(R, repeat=len(new)):
            aa = dict(assign)
            aa.update(zip(new, vals))
            if evl(aa) == 0:
                node(aa)

    node(dict(low))
    return leaves, nodes[0], rts


def main():
    PROG = "check16_progress.jsonl"
    done = set()
    if os.path.exists(PROG):
        for line in open(PROG):
            done.add(tuple(json.loads(line)["key"]))
    only = set(map(int, sys.argv[1].split(","))) if len(sys.argv) > 1 else None
    out = open(PROG, "a")
    for ci, (vd, gens) in enumerate(comps()):
        if only and ci not in only:
            continue
        if all((ci, n) in done for n in range(len(SETS))):
            continue
        t0 = time.time()
        F0 = flint.fq_default_ctx(P, vd)
        u0, v0 = point(F0, gens)
        Hv0 = [ev(F0, c, {u_: u0, v_: v0}) for c in Hc]
        k1 = lcm(
            *[g.degree() for g, e in flint.fq_default_poly_ctx(F0)(Hv0).factor()[1]]
        )
        Fl = Field(vd * k1)
        F = Fl.F
        u1, v1 = point(F, gens)
        Hv = [ev(F, c, {u_: u1, v_: v1}) for c in Hc]
        assert ev(F, D, {u_: u1, v_: v1}) != 0
        print(
            f"component {ci}: vdim {vd}, H split degree {k1}, field 19^{vd * k1}, u={u1 if vd == 1 else '...'}, v={v1 if vd == 1 else '...'}",
            flush=True,
        )
        for n, J in enumerate(SETS):
            if (ci, n) in done:
                continue
            leaves, nodes, rts = search(J, F, Hv, {7: F(1), 8: u1, 9: v1})
            res = []
            if leaves:
                eng = Eng(J, r, Fl, rts)
                for d, asg in leaves:
                    st = run_leaf(eng, asg, d, lambda rs: {7})
                    res.append(
                        dict(
                            d=d,
                            assign={k: str(x) for k, x in asg.items()},
                            dead=st["dead"],
                            survivors=st["survivors"],
                            singular=[s for s in st["singular"]],
                        )
                    )
            row = dict(key=[ci, n], J=J, nodes=nodes, leaves=len(leaves), lifts=res)
            out.write(json.dumps(row) + "\n")
            out.flush()
            print(
                f"   set {n} {J}: nodes {nodes}, leaves {len(leaves)}, survivors {sum(len(x['survivors']) for x in res)},"
                f" singular {sum(len(x['singular']) for x in res)}  ({round(time.time() - t0)} s)",
                flush=True,
            )


if __name__ == "__main__":
    main()
