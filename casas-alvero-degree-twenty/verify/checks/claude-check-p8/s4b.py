"""PROOF8 Section 4: lowest-degree search at 19 for r = 10 (indices 0,1,5,6,7,8,13,14) and r = 11 (3,4,9),
pivot 8 (and the later pivot r = 11, j = 9). Claude's own engine, 2026-12-12."""
import json, sys, subprocess, time
from math import comb
from itertools import product
import flint, sympy as sp
from p8engine import Epoly, Eint_const, A
P = 19
D = json.load(open("s1.json")); LAB = [(c0, tuple(s)) for c0, s in D["labels"]]
LAB = [(c0, s) for c0, s in LAB if not (s[0] == 0 and s[1] == 0)]          # PROOF8 sec. 2 restriction (verified)
KEPT = [(tuple(J), r) for J, r in D["kept"]]
REST = sorted([k for k in KEPT if k[1] not in (8, 9)], key=lambda k: (len(k[0]), k[0]))
z, u, v = sp.symbols("z u v")
def Hcoef(r, xs):
    """coefficients (list, z^0..z^11) of H as sympy exprs in the low residues xs (dict i -> expr)"""
    a = {r: sp.Integer(1)}
    for k in range(r - 1, 7, -1):
        a[k] = sp.expand(-sum(comb(20 - k, i - k) * a[i] * xs[k] ** (i - k) for i in range(k + 1, r + 1)))
    h = [sp.Integer(0)] * 12
    for i in range(8, r + 1): h[i - 8] += A[i] * a[i]
    Dv = sp.expand(sum(h)); h[11] -= Dv
    return [sp.expand(c) for c in h], Dv, a
def field_point(gens, k):
    """gens: (poly in u, poly in v,u) of a prime component; return F_{19^k} context and a point (u0, v0)"""
    F = flint.fq_default_ctx(P, k); PR = flint.fq_default_poly_ctx(F)
    def roots_of(expr, var, sub):
        e = sp.Poly(sp.expand(expr.subs(sub)) if sub else expr, var, domain=sp.ZZ) if not sub else None
        return e
    gu = sp.Poly(gens[0], u, domain=sp.ZZ).all_coeffs()[::-1]
    fu = PR([F(int(c) % P) for c in gu]); u0 = fu.roots()[0][0]
    gv = sp.Poly(gens[1], v, u, domain=sp.ZZ)
    cv = {}
    for (ev, eu), c in gv.terms(): cv[ev] = cv.get(ev, F(0)) + F(int(c) % P) * u0 ** eu
    fv = PR([cv.get(i, F(0)) for i in range(max(cv) + 1)]); v0 = fv.roots()[0][0]
    return F, PR, u0, v0
def evalH(F, hc, sub):
    out = []
    for c in hc:
        pc = sp.Poly(c, u, v, domain=sp.ZZ); s = F(0)
        for (eu, ev), cc in pc.terms(): s += F(int(cc) % P) * sub.get(u, F(0)) ** eu * sub.get(v, F(0)) ** ev
        out.append(s)
    return out
def splitting(F, PR, H):
    f = PR(H); d = 1
    from math import lcm
    for g, e in f.factor()[1]: d = lcm(d, g.degree())
    return d

def labels_ok(zeros, classes, labs):
    for c0, s in labs:
        if any(s[i - 8] != 0 for i in zeros): continue
        if any(len({s[i - 8] for i in cl}) > 1 for cl in classes): continue
        return True
    return False

def search(J, r, F, Hvals, low, tag, forcedW=None):
    """low: dict i -> residue for the low witnesses. Zero-residue witnesses are exact 0 or one of the m0 small roots
    W1..Wm0 (m0 = multiplicity of 0 in H); equal choices are the same witness. forcedW: dict i -> k for low
    witnesses known to be the small root Wk. Returns list of 'higher' leaves."""
    V, E = Epoly(J); Eint, B = Eint_const(J); tden = 19 - r
    labs = [(c0, s) for c0, s in LAB if all(s[i - 8] == c0 for i in J)]
    PR = flint.fq_default_poly_ctx(F); Hp = PR(Hvals)
    rts = Hp.roots(); assert sum(e for _, e in rts) == 11, ("H does not split", tag)
    mult = {x: e for x, e in rts}; m0 = mult.get(F(0), 0)
    R = [F(0)] + [x for x, e in rts if x != 0]
    for i, x in low.items(): assert x == 0 or Hp(x) == 0, ("low residue not a root", tag, i)
    simple_nz = {x for x, e in rts if e == 1 and x != 0}
    forcedW = forcedW or {}
    leaves = []; nodes = [0]
    def node(assign, wch):
        nodes[0] += 1
        zeros = {i for i, x in assign.items() if x == 0 and i not in wch}
        classes = {}
        for i, x in assign.items():
            if x in simple_nz: classes.setdefault(("r", x), []).append(i)
        for i, k in wch.items(): classes.setdefault(("w", k), []).append(i)
        cls = [c for c in classes.values() if len(c) > 1]
        if not labels_ok(zeros, cls, labs): return
        rep = {i: c[0] for c in cls for i in c}
        E2 = {}
        for m, val in E.items():
            if any(m[n] and V[n] in zeros for n in range(len(V))): continue
            m2 = [0] * len(V)
            for n, e in enumerate(m):
                if e: m2[V.index(rep.get(V[n], V[n]))] += e
            m2 = tuple(m2); E2[m2] = (E2.get(m2, 0) + val) % P
        E2 = {m: c for m, c in E2.items() if c and sum(m)}
        if not E2:
            assert Eint % 19 != 0; return
        d = min(sum(m) for m in E2); assert d < tden, (tag, J, d)
        Pd = {m: c for m, c in E2.items() if sum(m) == d}
        args = sorted({V[n] for m in Pd for n in range(len(V)) if m[n]})
        new = [i for i in args if i not in assign]
        def ev(a):
            tot = F(0)
            for m, c in Pd.items():
                t = F(c)
                for n, e in enumerate(m):
                    if e: t *= a[V[n]] ** e
                tot += t
            return tot
        if not new:
            if ev(assign) != 0: return
            leaves.append((d, dict(assign), dict(wch))); return
        for vals in product(R, repeat=len(new)):
            a = dict(assign); a.update(zip(new, vals))
            if ev(a) != 0: continue
            zr = [i for i, x in zip(new, vals) if x == 0]
            for ch in product(range(m0 + 1), repeat=len(zr)):
                w2 = dict(wch); w2.update({i: c for i, c in zip(zr, ch) if c})
                node(a, w2)
    zl = [i for i, x in low.items() if x == 0 and i not in forcedW]
    for ch in product(range(m0 + 1), repeat=len(zl)):
        w = dict(forcedW); w.update({i: c for i, c in zip(zl, ch) if c})
        node(dict(low), w)
    return leaves, nodes[0]

out = []
def run_point(r, comps_desc, low_expr, idxs, F, sub, tag):
    hc, Dv, a = Hcoef(r, low_expr)
    Hk = evalH(F, hc, sub)
    Dk = evalH(F, [Dv], sub)[0]
    if Dk == 0: print(tag, "D = 0 (excluded by Section 3)"); return
    PR = flint.fq_default_poly_ctx(F); k1 = splitting(F, PR, Hk)
    k0 = F.degree() if hasattr(F, "degree") else None
    return Hk, k1
t0 = time.time()
# ---- r = 10 ----
hc10, D10, _ = Hcoef(10, {8: sp.Integer(1), 9: u})
fl = sp.Poly(sp.expand(u * sum(c * u ** i for i, c in enumerate(hc10))), u, domain=sp.ZZ).set_modulus(19).factor_list()[1]
for g, e in fl:
    k0 = g.degree(); gco = [int(c) % P for c in g.all_coeffs()[::-1]]
    F0 = flint.fq_default_ctx(P, k0); u0 = flint.fq_default_poly_ctx(F0)([F0(c) for c in gco]).roots()[0][0]
    H0v = evalH(F0, hc10, {u: u0}); k1 = splitting(F0, flint.fq_default_poly_ctx(F0), H0v)
    F = flint.fq_default_ctx(P, k0 * k1); uu = flint.fq_default_poly_ctx(F)([F(c) for c in gco]).roots()[0][0]
    Hv = evalH(F, hc10, {u: uu})
    if evalH(F, [D10], {u: uu})[0] == 0: print("r=10 u-orbit", gco, "D=0 skip"); continue
    for n, (J, r) in enumerate(REST):
        if r != 10 or any(i in J for i in (8, 9)): continue
        lv, nn = search(J, 10, F, Hv, {8: F(1), 9: uu}, f"r10 deg{k0}")
        print("r=10 u-orbit deg", k0, "field", k0 * k1, "index", n, J, "nodes", nn, "higher leaves:", [(d, len(a)) for d, a, w in lv]); sys.stdout.flush()
        out.append(("r10", k0, n, lv))
print("r=10 done", round(time.time() - t0), "s")
