"""PROOF8 Section 6 (prime 17), first stages. Claude, 2026-12-12."""
from math import comb
from itertools import product
import json, flint, sympy as sp
D = json.load(open("s1.json")); KEPT = [(tuple(J), r) for J, r in D["kept"]]
REST = sorted([k for k in KEPT if k[1] not in (8, 9)], key=lambda k: (len(k[0]), k[0]))
IDX17 = [2, 10, 11, 15, 16, 17]
p = 17
print("Lucas at 17: C(20,i) nonzero mod 17 for i in", [i for i in range(21) if comb(20, i) % 17])
print("C(20,i) - C(3,i-17) divisible by 17 for 8<=i<=20:", all((comb(20, i) - (comb(3, i - 17) if i >= 17 else 0)) % 17 == 0 for i in range(8, 21)))
mul = {i: ((comb(20, i) - (comb(3, i - 17) if i >= 17 else 0)) // 17) % 17 for i in range(8, 21)}
F = flint.fq_default_ctx(17, 2); PR = flint.fq_default_poly_ctx(F); x = PR.gen()
cube = [r_ for r_, e in (x ** 3 - 1).roots()]; assert len(cube) == 3
# ---- small centroid ----
for n in IDX17:
    J = REST[n][0]
    if 17 in J: print("index", n, "small centroid: impossible (17 in J forces b17 = -c^3, residue 0)"); continue
    off = [k for k in range(8, 17) if k not in J]
    surv = []
    for vals in product([F(0)] + cube, repeat=len(off)):
        Y = dict(zip(off, vals)); Y.update({k: F(0) for k in J if k < 17}); Y[17] = F(1)
        b = {20: F(1), 19: F(0), 18: F(0), 17: F(-1)}
        for k in range(16, 7, -1):
            b[k] = -sum((F(comb(20 - k, i - k)) * b[i] * Y[k] ** (i - k) for i in range(k + 1, 21)), F(0))
        Dv = sum((F(mul[i]) * b[i] for i in range(8, 21)), F(0))
        if Dv == 0: surv.append(tuple(str(Y[k]) for k in off))
    print("index", n, "small centroid survivors (orders", off, "):", surv)
# ---- index 15 small centroid: exact polynomial in c, U, V ----
J = REST[15][0]; c, U, V = sp.symbols("c U V")
Y = {k: c for k in J}; Y.update({9: sp.Integer(1), 12: c * U, 15: c * V, 17: sp.Integer(1), 19: c})
b = {20: sp.Integer(1)}
for k in range(19, 7, -1):
    b[k] = sp.expand(-sum(comb(20 - k, i - k) * b[i] * Y[k] ** (i - k) for i in range(k + 1, 21)))
Dexpr = sp.expand(sum(((comb(20, i) - (comb(3, i - 17) if i >= 17 else 0)) // 17) * b[i] for i in range(8, 21)))
Pc = sp.Poly(Dexpr, c)
co = {k: sp.Poly(Pc.coeff_monomial(c ** k), U, V, domain=sp.ZZ).set_modulus(17).as_expr() if Pc.coeff_monomial(c ** k) != 0 else 0 for k in range(3)}
print("index 15, (f(1)-N17(1))/17 by powers of c mod 17:", co)
Z = sp.Symbol("Z")
scaled = sp.Poly(Z * (3 * Z - 180 + 177 * Z ** 9), Z, modulus=17)
quad = sp.Poly(5 - 6 * Z + 3 * Z ** 2, Z, modulus=17)
print("gcd(z(3z-180+177z^9), 5-6z+3z^2) mod 17:", sp.gcd(scaled, quad))
# derive the scaled polynomial: -12 A8 + A9 z, top fixed by root 1
A = {i: comb(20, i) // 17 for i in range(8, 17)}
print("-12A8, A9 mod 17:", (-12 * A[8]) % 17, A[9] % 17, " vs PROOF8: -180 =", (-180) % 17, ", 3")
# ---- unit centroid ----
for n in IDX17:
    J = REST[n][0]; req = [k for k in J if k <= 16]
    rows = []
    for I_bits in product((0, 1), repeat=9):
        I = [k for k, bit in zip(range(8, 17), I_bits) if bit]
        if not all(k in I for k in req): continue
        Y = {k: (1 if k in I else 0) for k in range(8, 17)}
        b = {20: 1, 19: -1, 18: 1, 17: -1}
        for k in range(16, 7, -1):
            b[k] = -sum(comb(20 - k, i - k) * b[i] * Y[k] ** (i - k) for i in range(k + 1, 21))
        f1 = sum(comb(20, i) * b[i] for i in range(8, 21))
        if f1 % 289 == 0:
            fp = sum(i * comb(20, i) * b[i] for i in range(8, 21)); assert fp % 17 == 0
            rows.append(("".join(map(str, I_bits)), (fp // 17) % 17))
    print("index", n, "unit centroid rows:", len(rows), rows)
