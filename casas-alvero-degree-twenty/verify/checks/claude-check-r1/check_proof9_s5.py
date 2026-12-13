"""PROOF9 Section 5: case 22 (J = 12,13,15,16,17), r = 12. Claude's own code, 2026-12-12.
Parameters u = z10, w = z11 (z9 = 1). h linear in w. Points (u,w): H(u)=0, u != 0, and (w = 0 or H(w) = 0)."""
from math import comb
import time
import sympy as sp
import flint
from p9lift import *
exec(open("check_proof9_s1.py").read().split("# centroid sets at 19")[0])
def compat(n, groups, zeros):
    J = CASES[n]
    for c0, s in labels:
        if not all(s[i - 9] == (1 if c0 else 0) for i in J): continue
        if not all(s[i - 9] == 0 for i in zeros): continue
        if all(len({s[i - 9] for i in idx}) == 1 for idx in groups): return True
    return False
u, w, z = sp.symbols("u w z")
Av = {i: comb(20, i) // 19 for i in range(9, 13)}
a = {12: 1}; X = {9: 1, 10: u, 11: w}
for k in (11, 10, 9):
    a[k] = sp.expand(-sum(comb(20 - k, i - k) * a[i] * X[k] ** (i - k) for i in range(k + 1, 13)))
h = sp.expand(sum(Av[i] * a[i] * z ** (i - 9) for i in range(9, 13)))
H = sp.expand(h - h.subs(z, 1) * z ** 10)
mod = lambda e: sp.Poly(sp.expand(e), *sorted(e.free_symbols, key=str), modulus=19) if e.free_symbols else e % 19
Huu = sp.expand(H.subs(z, u))
P = sp.Poly(Huu, w); assert P.degree() == 1
bu, au = P.coeff_monomial(w), -P.coeff_monomial(1)     # H(u;u,w) = -a(u) + b(u) w
g_ab = sp.gcd(sp.Poly(au, u, modulus=19), sp.Poly(bu, u, modulus=19)); print("gcd(a,b) =", g_ab)
def ffac(poly_sym, var):
    c = sp.Poly(poly_sym, var, modulus=19).all_coeffs()[::-1]
    Rx = flint.fmpz_mod_poly_ctx(19); f = Rx([int(x) % 19 for x in c]); return f.factor()[1]
pts = []   # (description, factor polynomial in one variable, how to get (u,w))
for gq, e in ffac(au, u): pts.append(("w=0", gq, "u"))
for gq, e in ffac(sp.expand(H.subs({u: 1, z: w})), w): pts.append(("u=1", gq, "w"))
# general branch: w = a/b, numerator of b^11 H(a/b; u, a/b)
Hw = sp.expand(H.subs(z, w)); deg_w = sp.Poly(Hw, w).degree()
num = sp.expand(sp.Poly(Hw, w).as_expr().subs(w, sp.Symbol("W")))
W = sp.Symbol("W"); polyW = sp.Poly(Hw.subs(w, W), W)
N = sp.expand(sum(c * au ** k * bu ** (deg_w - k) for (k,), c in zip(polyW.monoms(), polyW.coeffs())))
for gq, e in ffac(N, u): pts.append(("w=a/b", gq, "u"))
print("branches/factor degrees:", [(d, g.degree()) for d, g, _ in pts])
results = []
for desc, gq, var in pts:
    dg = gq.degree(); Fd = Field(dg); Pq = Fd.P; Xp = Pq.gen()
    rootf = sum((Fd.el(int(c)) * Xp ** i for i, c in enumerate(gq.coeffs())), Pq(0)).roots()[0][0]
    if var == "u":
        uu = rootf
        if desc == "w=0": ww = Fd.el(0)
        else:
            bv = sum((Fd.el(int(c)) * uu ** k for (k,), c in zip(sp.Poly(bu, u, modulus=19).monoms(), sp.Poly(bu, u, modulus=19).coeffs())), Fd.el(0))
            if bv == 0: results.append((desc, dg, "b(u)=0: discarded (factor shared with b)")); continue
            av = sum((Fd.el(int(c)) * uu ** k for (k,), c in zip(sp.Poly(au, u, modulus=19).monoms(), sp.Poly(au, u, modulus=19).coeffs())), Fd.el(0))
            ww = av / bv
    else:
        uu, ww = Fd.el(1), rootf
    if uu == 0: results.append((desc, dg, "u = 0 excluded")); continue
    # H(z;uu,ww) as polynomial over Fd
    Hz = sp.Poly(H, z)
    def ev(expr):
        pe = sp.Poly(expr, u, w, modulus=19)
        return sum((Fd.el(int(c)) * uu ** i * ww ** j for (i, j), c in zip(pe.monoms(), pe.coeffs())), Fd.el(0))
    hc = [ev(Hz.coeff_monomial(z ** k)) for k in range(11)]
    if hc[10] == 0: results.append((desc, dg, "deg H < 10: discarded (h(1) = 0 excluded by Section 2)")); continue
    Hp = sum((c * Xp ** k for k, c in enumerate(hc)), Pq(0))
    assert Hp(uu) == 0 and (ww == 0 or Hp(ww) == 0)
    # linear form at degree 1: 10 w + 4 z14 + 5 z18 = 0  (own: from E)
    J = CASES[22]; one = Fd.el(1)
    Lf = {i: E_S(Fd, 2, J, {i: Ser(Fd, 2, [Fd.el(0), one])}).c[1] for i in (9, 10, 11, 14, 18)}
    Lf = {i: v for i, v in Lf.items() if v != 0}
    assert set(Lf) == {11, 14, 18}
    # z14 = s, z18 = l(s): z18 = -(L11 w + L14 s)/L18
    lpoly = -(Lf[11] * ww + Lf[14] * Xp) * Lf[18] ** -1
    comp = Pq(0); 
    for k, c in enumerate(hc): comp = comp + c * lpoly ** k
    G = (Xp * Hp).gcd(lpoly * comp)
    G = G * G.leading_coefficient() ** -1 if G.degree() >= 0 else G
    ok_gcd = (G == Xp - ww)
    H0 = hc[0]
    # groups: z11 = z14 = z18 = w ; y9 = q ; y10 residue uu
    zz = {9: one, 10: uu, 11: ww, 14: ww, 18: ww}
    grp = {}
    for i, v in zz.items():
        if v != 0: grp.setdefault(str(v), []).append(i)
    zeros = [i for i, v in zz.items() if v == 0]
    if zeros and H0 == 0: results.append((desc, dg, "ZERO RESIDUE WITH H(0)=0: needs branching")); continue
    groups = [(sorted(ix), zz[ix[0]], 9 in ix) for ix in grp.values()]
    if not compat(22, [g for g, _, _ in groups], zeros):
        results.append((desc, dg, f"gcd=z-w:{ok_gcd}; excluded by 5-adic labels (groups {[g for g,_,_ in groups]})")); continue
    cf, err = lift(Fd, 7, 1, J, groups, 3, 3)
    if cf is None: results.append((desc, dg, f"gcd=z-w:{ok_gcd}; LIFT FAIL {err}")); continue
    Ev = E_after(Fd, 7, 1, J, groups, cf)
    results.append((desc, dg, f"gcd=z-w:{ok_gcd}; u==w:{uu == ww}; E first nonzero order {Ev.val()}; groups {[g for g,_,_ in groups]}"))
for r_ in results: print(r_)
