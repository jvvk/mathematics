"""PROOF8 Section 4, r = 11 (indices 3, 4, 9): all components of the low system, pivot 8, plus later pivot. Claude."""
import subprocess, sys, time
import sympy as sp, flint
from math import lcm
exec(open("s4b.py").read().split("\nout = []\n")[0])     # reuse definitions (search, Hcoef, evalH, splitting, LAB, REST)
hc, Dv, a = Hcoef(11, {8: sp.Integer(1), 9: u, 10: v})
H = sum(c * z ** i for i, c in enumerate(hc))
e1 = sp.expand(u * H.subs(z, u)); e2 = sp.expand(v * H.subs(z, v))
src = ("ring R = 19,(v,u),lp; short=0; ideal I = " + str(e1).replace("**", "^") + "," + str(e2).replace("**", "^") +
       "; LIB \"primdec.lib\"; list L = minAssGTZ(I); int n; for(n=1;n<=size(L);n++){print(\"COMP\"); print(vdim(std(L[n]))); print(string(L[n][1])); print(string(L[n][2]));} quit;")
txt = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=1200).stdout
comps = []
for blk in txt.split("COMP")[1:]:
    ln = [x for x in blk.strip().splitlines() if x.strip()]
    comps.append((int(ln[0]), sp.sympify(ln[1].replace("^", "**")), sp.sympify(ln[2].replace("^", "**"))))
print("components:", len(comps), "degrees:", sorted(c[0] for c in comps), " total", sum(c[0] for c in comps))
t0 = time.time()
LEAVES = []
def point_in(k, g1, g2):
    """field F_{19^k} and a point (u0, v0) on the component {g1 = g2 = 0} (one of g1, g2 is univariate)"""
    F = flint.fq_default_ctx(P, k); PR = flint.fq_default_poly_ctx(F)
    def uni(g, var):
        return PR([F(int(c) % P) for c in sp.Poly(g, var, domain=sp.ZZ).all_coeffs()[::-1]])
    pts = []
    if not g1.has(v): gu, gv = g1, g2
    else: gu, gv = g2, g1
    assert not gu.has(v)
    if not gu.has(u): raise ValueError
    for u0, _ in uni(gu, u).roots():
        pv = sp.Poly(gv, v, u, domain=sp.ZZ); cv = {}
        for (ev, eu), c in pv.terms(): cv[ev] = cv.get(ev, F(0)) + F(int(c) % P) * u0 ** eu
        for v0, _ in PR([cv.get(i, F(0)) for i in range(max(cv) + 1)]).roots():
            return F, u0, v0
    return None
for k0, g1, g2 in comps:
    F0, u0, v0 = point_in(k0, g1, g2)
    Hk = evalH(F0, hc, {u: u0, v: v0})
    if evalH(F0, [Dv], {u: u0, v: v0})[0] == 0: print("component", k0, g1, "D=0, skip"); continue
    k1 = splitting(F0, flint.fq_default_poly_ctx(F0), Hk)
    F, uu, vv = point_in(k0 * k1, g1, g2)
    Hv = evalH(F, hc, {u: uu, v: vv})
    for n, (J, r) in enumerate(REST):
        if n not in (3, 4, 9): continue
        lv, nn = search(J, 11, F, Hv, {8: F(1), 9: uu, 10: vv}, f"r11 deg{k0}")
        if lv: LEAVES.append((n, J, k0, str(g1)[:40], lv))
        print("r=11 comp deg", k0, "field", k0 * k1, "index", n, "nodes", nn, "higher:", [(d, len(a)) for d, a, w in lv], round(time.time() - t0), "s"); sys.stdout.flush()
# later pivot: x8 = 0, x9 = 1, x10 = 10
hcb, Dvb, ab = Hcoef(11, {8: sp.Integer(0), 9: sp.Integer(1), 10: v})
F0 = flint.fq_default_ctx(P, 1); Hk = evalH(F0, hcb, {v: F0(10)})
k1 = splitting(F0, flint.fq_default_poly_ctx(F0), Hk); F = flint.fq_default_ctx(P, k1); Hv = evalH(F, hcb, {v: F(10)})
print("later pivot: H =", [str(c) for c in Hk], "H(0) =", Hk[0], "split degree", k1)
for n, (J, r) in enumerate(REST):
    if n not in (3, 4, 9): continue
    lv, nn = search(J, 11, F, Hv, {8: F(0), 9: F(1), 10: F(10)}, "later pivot", forcedW={8: 1})
    print("later pivot index", n, "nodes", nn, "higher:", [(d, len(a)) for d, a, w in lv])
    if lv: LEAVES.append((n, J, "later", "", lv))
import pickle
pickle.dump([(n, J, k, g, [(d, {i: str(x) for i, x in a.items()}, dict(w)) for d, a, w in lv]) for n, J, k, g, lv in LEAVES], open("s4c_leaves.pkl", "wb"))
print("leaf summary:", [(n, k, [(d) for d, a, w in lv]) for n, J, k, g, lv in LEAVES])
