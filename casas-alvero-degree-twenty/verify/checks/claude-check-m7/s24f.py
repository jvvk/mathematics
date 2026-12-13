"""Check 24 numeric facts (Claude 2026-12-13)."""
from math import comb
import flint
import sympy as sp
from low17 import system, hpoly, X, z
P = 17
c = {i: (comb(20, i) - comb(13, i - 7) * comb(20, 7)) // 17 for i in (10, 11, 12)}
print("c10, c11, c12 mod 289:", [c[i] % 289 for i in (10, 11, 12)], " v17(c10) =", sp.multiplicity(17, c[10]))
print("c12 - 9*c11*omega mod 17: 1 + 9 omega ->", (c[12] % 17, (-9 * c[11]) % 17), " (-2)^3 mod 17 =", pow(-2, 3, 17))
for x11 in (-3, 0):
    print(f"pivot 10, x11 = {x11}: a10 = 90 x11 - 45 = {(90 * x11 - 45) % 17} mod 17")
# pivot 10, D = 0, x11 = -3: H = h
h, D, a = hpoly(12, {7: sp.Integer(0), 8: sp.Integer(0), 9: sp.Integer(0), 10: sp.Integer(1), 11: sp.Integer(-3)})
Hp = sp.Poly(h, z, modulus=P)
print("pivot 10, x11 = -3: D =", D % 17, " H =", Hp.as_expr(), " roots with multiplicity:", flint.nmod_poly([int(c) % P for c in Hp.all_coeffs()[::-1]], P).factor())
# inner endpoint 10 polynomial for pivot 7 (1,0,0)
h10, D10, _ = hpoly(10, {7: sp.Integer(1), 8: sp.Integer(0), 9: sp.Integer(0)})
print("inner endpoint 10 polynomial:", sp.Poly(h10, z, modulus=P).as_expr(), " D' =", D10 % 17)
# D = 0 pivot 7 points with x10 = 0: H(0)
F = flint.fq_default_ctx(P, 2); g = F.gen()
pts = [("3*z + 16", "3*z + 16", "0", "6*z + 1"), ("14*z + 2", "14*z + 2", "0", "11*z + 7"), ("2*z + 14", "4*z + 11", "0", "2*z + 14"), ("15*z + 16", "13*z + 15", "0", "15*z + 16")]
def toF(s):
    e = sp.sympify(s); p = sp.Poly(e, sp.Symbol("z")) if e.free_symbols else None
    return F(int(e) % P) if p is None else sum((F(int(cc) % P) * g ** k for (k,), cc in p.terms()), F(0))
eqs, vars_, H, D, a = system(12, 7, True)
H0 = sp.Poly(H.subs(z, 0), X[8], X[9], X[10], X[11])
for pt in pts:
    v = [toF(s) for s in pt]
    val = sum((F(int(cc) % P) * v[0] ** m[0] * v[1] ** m[1] * v[2] ** m[2] * v[3] ** m[3] for m, cc in H0.terms()), F(0))
    print("D = 0 point", pt, "H(0) =", val)
print("field check: z is the msolve-printed generator only if F's modulus matches; modulus", F.modulus())
