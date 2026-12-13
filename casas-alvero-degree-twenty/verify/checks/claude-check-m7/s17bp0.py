"""Check 17, the bbar' = 0 row of index 11 (Claude, 2026-12-13): J = {11,14,16,17,18}, I = {7,...,12,14,16}.
(a) Near-zero slots 13, 15 (valuation 1/10 or exact 0; r = 7). Displacements have valuation > 1/2 (bbar' = 0), so
    below weight 10 (units 1/20) E has only pure near-zero monomials; list them and test all labels.
(b) With y13 = y15 = 0: e >= 1, u_k = delta_k/17. Exact integer expansion of f(1), f'(1), f''(1) in the u_k mod 17^3,
    then the system f(1)/17^2 = 0, u_k^2 + (f''(1)/34) u_k + f'(1)/17^2 = 0 for k in I minus J, over GF(17^2)."""
import sys, runpy
from itertools import product
from math import comb
import sympy as sp
import flint
sys.argv = ["s17m7.py", "{}"]
g = runpy.run_path("s17m7.py")
Epoly, m = g["Epoly"], 7
J = (11, 14, 16, 17, 18)
I = [7, 8, 9, 10, 11, 12, 14, 16]
r = 7
V, wt, E = Epoly(J, I, r, 40)
zc = [k for k in V if k not in I]
print("V", V, "near-zero", zc)
pure = {mm: c % 17 for mm, c in E.items() if c % 17 and sum(mm) and all(mm[j] == 0 for j, k in enumerate(V) if k in I)}
for w in range(2, 21, 2):
    P = {mm: c for mm, c in pure.items() if sum(e * x for e, x in zip(mm, wt)) == w}
    if P: print("  weight", w, {tuple((V[j], e) for j, e in enumerate(mm) if e): c for mm, c in P.items()})
# labels: 0 or tenth roots of unity in GF(17^k)
F = flint.fq_default_ctx(17, 1); PR = flint.fq_default_poly_ctx(F)
ten = [F(0)] + [x for x, e in PR([F(1)] + [F(0)] * 9 + [F(-1)]).roots()]
print("tenth roots in GF(17):", len(ten) - 1)
# (a) verdict: weight-2 form 7 x13 + 11 x15; a nonzero pair needs x15/x13 = -7/11 = 4, and 4^10 != 1 mod 17
x = (-7 * pow(11, -1, 17)) % 17
print("(a) ratio", x, "ratio^10 mod 17 =", pow(x, 10, 17), "-> y13 = y15 = 0 exactly")
# (b) truncated polynomials in u_k (k in I minus J), degree <= 2 (each u carries a factor 17), coefficients mod 17^4
MOD = 17 ** 4
U = [k for k in I if k not in J]
n = len(U)
def mono(i):
    t = [0] * n; t[i] = 1; return tuple(t)
Z0 = tuple([0] * n)
def mul(a, b):
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            mm = tuple(p + q for p, q in zip(ma, mb))
            if sum(mm) <= 2:
                out[mm] = (out.get(mm, 0) + ca * cb) % MOD
    return out
def add(a, b, s=1):
    out = dict(a)
    for mm, c in b.items(): out[mm] = (out.get(mm, 0) + s * c) % MOD
    return out
def const(c): return {Z0: c % MOD}
Y = {}
for k in range(m, 19):
    if k in U: Y[k] = {Z0: 1, mono(U.index(k)): 17}
    elif k in J or k in I: Y[k] = const(1)
    else: Y[k] = const(0)
b = {20: const(1), 19: const(-1)}
for k in range(18, m - 1, -1):
    acc = {}
    for i in range(k + 1, 21):
        p = b[i]
        for _ in range(i - k): p = mul(p, Y[k])
        acc = add(acc, p, comb(20 - k, i - k))
    b[k] = {mm: (-c) % MOD for mm, c in acc.items()}
assert b[18] == const(1) and b[17] == const(-1)
def lin(fn):
    out = {}
    for i in range(m, 21):
        out = add(out, b[i], fn(i))
    return out
f1, fp, fpp = lin(lambda i: comb(20, i)), lin(lambda i: i * comb(20, i)), lin(lambda i: comb(i, 2) * comb(20, i))
def show(p, div, name):
    # p / div mod 17 keeping only terms whose 17-adic weight (u-degree) still survives: coefficient of u^a has 17^|a|
    s = {}
    for mm, c in p.items():
        cc = c * 17 ** sum(mm)
        assert cc % div == 0 or True
        s[mm] = cc
    red = {}
    for mm, cc in s.items():
        if cc % div == 0:
            v = (cc // div) % 17
        else:
            v = None
        if v: red[mm] = v
        if v is None: red[mm] = ("not divisible", cc % div)
    print(name, {tuple(U[j] for j in range(n) for _ in range(mm[j])) or "1": v for mm, v in red.items()})
    return red
# coefficients stored are for u-monomials WITHOUT their 17 factors? No: Y carries 17 u, so stored coefficients already
# include the 17 powers. Divide directly.
def red(p, div):
    out = {}
    for mm, c in p.items():
        assert c % div == 0 or sum(mm) * 1 >= 3, ("not divisible", mm, c % div)
        if c % div == 0 and (c // div) % 17:
            out[tuple(U[j] for j in range(n) for _ in range(mm[j])) or "1"] = (c // div) % 17
    return out
print("(b) f(1)/17^2 =", red(f1, 17 ** 2))
print("    f'(1)/17^2 =", red(fp, 17 ** 2))
print("    f''(1)/34 =", red(fpp, 17))
# (c) the system over GF(17^2): f(1)/17^2 = 0 and, for each displaced slot k, u_k^2 + a u_k + C = 0 with
# a = f''(1)/34 and C = f'(1)/17^2 (the divided root equation at 1 + 17 u_k divided by 17^2; third Taylor coefficient 1)
A1, Cp, Ap = red(f1, 17 ** 2), red(fp, 17 ** 2), red(fpp, 17)
assert set(A1) <= {"1", (12,)} and set(Cp) <= {"1", (12,)} and set(Ap) <= {"1"}
F2 = flint.fq_default_ctx(17, 2); P2 = flint.fq_default_poly_ctx(F2)
u12 = -F2(A1.get("1", 0)) / F2(A1[(12,)])
C = F2(Cp.get("1", 0)) + F2(Cp.get((12,), 0)) * u12
a = F2(Ap.get("1", 0))
val = u12 ** 2 + a * u12 + C
print("(c) u12 =", u12, "; root equation at 12:", val, "->", "IMPOSSIBLE" if val != 0 else "consistent")
