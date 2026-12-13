"""Check 20 at 19 (r = 11, pivot 7, D != 0), the 28 entries not closed by c20chain.py (Claude 2026-12-13, own code;
check16.py adapted to r = 11). For each entry: the orbit point (u, v, w) over F19[t]/(f), the splitting field of H over
it, the lowest-form search of E (exact zeros, merging only at simple labels, 5-adic labels with y7, y8, y9 not all 0),
then lift7.run_leaf on every leaf (Newton in F[[q]], q = y7, E tested through degree 18 - r = 7).
Indices 3, 4, 10 = J {11,13,16,18}, {11,14,15,16}, {11,12,15,16,17}.
Progress: c20lift_progress.jsonl (one line per entry and set; resumable). Status: python3 c20lift.py status"""

import json
import os
import sys
import time
from itertools import product
from math import lcm

import flint

import c20chain as C
from engine import Eint_const, Epoly, Field
from lift7 import LAB, Eng, labels_ok, run_leaf

P = 19
m = 7
r = 11
LABF = [(c0, s) for c0, s in LAB if not (s[0] == 0 and s[1] == 0 and s[2] == 0)]
SETS = {3: [11, 13, 16, 18], 4: [11, 14, 15, 16], 10: [11, 12, 15, 16, 17]}
PROG = "c20lift_progress.jsonl"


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
    leaves, nodes = [], [0]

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
        if d >= tden:
            leaves.append(
                (tden, dict(assign))
            )  # nothing below valuation one: lift/valuation-one test
            return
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


def status():
    if not os.path.exists(PROG):
        print("no progress yet")
        return
    rows = [json.loads(l) for l in open(PROG)]
    ents = {tuple(x["key"][:1]) for x in rows}
    surv = sum(len(l["survivors"]) for x in rows for l in x["lifts"])
    sing = sum(len(l["singular"]) for x in rows for l in x["lifts"])
    print(
        f"{len(rows)} (entry, set) rows over {len(ents)} entries of 28; survivors {surv}, singular {sing}"
    )


def main():
    todo = [json.loads(l) for l in open("c20chain.jsonl")]
    todo = [t for t in todo if t["verdict"] != "all dead"]
    ents = C.orbits()
    done = set()
    if os.path.exists(PROG):
        done = {tuple(json.loads(l)["key"]) for l in open(PROG)}
    out = open(PROG, "a")
    for t in todo:
        n = t["key"][0]
        o = ents[n]
        if all((n, idx) in done for idx in SETS):
            continue
        t0 = time.time()
        f = flint.nmod_poly(o["poly"], P)
        k0 = f.degree()
        F0 = flint.fq_default_ctx(P, k0) if k0 > 1 else flint.fq_default_ctx(P, 1)
        PR0 = flint.fq_default_poly_ctx(F0)
        g0 = PR0([F0(int(c)) for c in o["poly"]]).roots()[0][0]
        el = lambda F, g, cs: sum((F(int(c)) * g**i for i, c in enumerate(cs)), F(0))
        u0, v0, w0 = (el(F0, g0, o[k]) for k in ("x8", "x9", "x10"))
        H0 = [C.evpoly(type("X", (), {"K": F0})(), c, (u0, v0, w0)) for c in C.Hco]
        k1 = lcm(*[g.degree() for g, e in PR0(H0).factor()[1]])
        Fl = Field(k0 * k1)
        F = Fl.F
        g = flint.fq_default_poly_ctx(F)([F(int(c)) for c in o["poly"]]).roots()[0][0]
        u, v, w = (el(F, g, o[k]) for k in ("x8", "x9", "x10"))
        Hv = [C.evpoly(type("X", (), {"K": F})(), c, (u, v, w)) for c in C.Hco]
        assert C.evpoly(type("X", (), {"K": F})(), C.Dpo, (u, v, w)) != 0
        print(
            f"entry {n} {o['src']} deg {k0}: H split degree {k1}, field 19^{k0 * k1}",
            flush=True,
        )
        for idx, J in SETS.items():
            if (n, idx) in done:
                continue
            leaves, nodes, rts = search(J, F, Hv, {7: F(1), 8: u, 9: v, 10: w})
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
            row = dict(
                key=[n, idx],
                J=J,
                nodes=nodes,
                leaves=len(leaves),
                lifts=res,
                mult=[e for _, e in rts],
            )
            out.write(json.dumps(row, default=str) + "\n")
            out.flush()
            print(
                f"   index {idx}: nodes {nodes}, leaves {len(leaves)}, survivors {sum(len(x['survivors']) for x in res)},"
                f" singular {sum(len(x['singular']) for x in res)}  ({round(time.time() - t0)} s)",
                flush=True,
            )


if __name__ == "__main__":
    status() if sys.argv[1:] == ["status"] else main()
