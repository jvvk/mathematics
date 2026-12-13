"""PROOF8 Sections 4-5: lift every first-order leaf (pivot 8) at 19 and test E below order 19 - r. Claude 2026-12-12."""
import sys, time
from itertools import product
import flint, sympy as sp
exec(open("s4b.py").read().split("\nout = []\n")[0])
from lift import S, lift_classes, Eof
from p8engine import Epoly
def dist(J, k): return min(j for j in list(J) + [19] if j > k) - k
def test_leaf(J, r, F, Hv, d, assign, wch, L):
    PR = flint.fq_default_poly_ctx(F); rts = PR(Hv).roots(); mult = {x: e for x, e in rts}
    R = [F(0)] + [x for x, e in rts if x != 0]; m0 = mult.get(F(0), 0)
    V, Ep = Epoly(J)
    extra = [k for k in V if k not in assign and dist(J, k) <= L]
    results = []
    for vals in product(R, repeat=len(extra)):
        a = dict(assign); a.update(zip(extra, vals))
        zr = [k for k in extra if a[k] == 0]
        for ch in product(range(m0 + 1), repeat=len(zr)):
            w = dict(wch); w.update({k: c for k, c in zip(zr, ch) if c})
            # classes
            groups = {}
            for k, x in a.items():
                if x == 0 and k not in w: continue                    # exact zero
                if x == 0: key = ("w", w[k])
                elif mult[x] == 1: key = ("r", x)
                else: key = ("d", x, k)                               # double residue: each witness separately
                groups.setdefault(key, []).append(k)
            # double residues: only the pivot's residue 1 is supported (exact pivot or other root)
            opts = []
            for key, idx in groups.items():
                if key[0] == "d":
                    if key[1] != F(1): return [("UNSUPPORTED double residue", str(key[1]))]
                    opts.append([(idx, "pivotmerge"), (idx, "pdouble")]) if 8 not in idx else opts.append([(idx, "pivot")])
                else:
                    opts.append([(idx, "pivot" if 8 in idx else "simple")])
            for choice in product(*opts):
                cls = []; piv = []
                for idx, kind in choice:
                    if kind == "pivotmerge": piv += idx
                    else: cls.append([idx, kind])
                for c in cls:
                    if c[1] == "pivot": c[0] = c[0] + piv
                if not any(c[1] == "pivot" for c in cls): cls.append([[8] + piv, "pivot"])
                # pdouble witnesses with equal 'other root' are the same root: merge them
                pd = [c for c in cls if c[1] == "pdouble"]
                if len(pd) > 1:
                    cls = [c for c in cls if c[1] != "pdouble"] + [[sum((c[0] for c in pd), []), "pdouble"]]
                classes = [(tuple(c[0]), (F(1) if c[1] in ("pivot", "pdouble") else a[c[0][0]]), c[1]) for c in cls]
                Z, err = lift_classes(F, L + 1, J, r, classes)
                if Z is None: results.append(("LIFT FAIL", err, {k: str(x) for k, x in a.items()})); continue
                e = Eof(F, L + 1, J, r, Z); n = e.first()
                if n is None or n > L: results.append(("SURVIVES to order", L, {k: str(x) for k, x in a.items()}, dict(w), [c[2] for c in classes]))
    return results
t0 = time.time()
hc10, D10, _ = Hcoef(10, {8: sp.Integer(1), 9: u})
fl = sp.Poly(sp.expand(u * sum(c * u ** i for i, c in enumerate(hc10))), u, domain=sp.ZZ).set_modulus(19).factor_list()[1]
tot = 0
for g, e in fl:
    k0 = g.degree(); gco = [int(c) % P for c in g.all_coeffs()[::-1]]
    F0 = flint.fq_default_ctx(P, k0); u0 = flint.fq_default_poly_ctx(F0)([F0(c) for c in gco]).roots()[0][0]
    k1 = splitting(F0, flint.fq_default_poly_ctx(F0), evalH(F0, hc10, {u: u0}))
    F = flint.fq_default_ctx(P, k0 * k1); uu = flint.fq_default_poly_ctx(F)([F(c) for c in gco]).roots()[0][0]
    Hv = evalH(F, hc10, {u: uu})
    for n, (J, r) in enumerate(REST):
        if n not in (0, 1, 5, 6, 7, 8, 13, 14): continue
        lv, nn = search(J, 10, F, Hv, {8: F(1), 9: uu}, "r10")
        for d, a, w in lv:
            tot += 1
            res = test_leaf(J, 10, F, Hv, d, a, w, d + 1)
            print("r=10 u-orbit", gco, "index", n, "d", d, {k: str(x) for k, x in a.items()}, "->", "EXCLUDED" if not res else res); sys.stdout.flush()
print("r=10 leaves tested:", tot, round(time.time() - t0), "s")
