"""Check 27, r = 10, d > t facts (Claude 2026-12-13). Index 13 row I = {10,12,13,15,16}, J' = J + {18}."""
from math import comb
import sympy as sp
from low17 import hpoly
import s17gen as G17
z = sp.Symbol("z")
h, D, a = hpoly(10, {7: sp.Integer(1), 8: sp.Integer(0), 9: sp.Integer(0)})
print("h(pivot 7, x8 = x9 = 0) mod 17:", sp.Poly(h, z, modulus=17).as_expr(), " D mod 17:", D % 17)
Jp = (12, 13, 15, 16, 17, 18); I = [10, 12, 13, 15, 16]
V, wt, E = G17.Epoly(Jp, I, lambda k: 99 if k in I else 2, 10**6)
lin = {V[j]: E.get(tuple(1 if t == j else 0 for t in range(len(V))), 0) % 17 for j in range(len(V))}
print("E variables", V, " linear coefficients mod 17:", lin)
inv = pow(3, -1, 17)
print("(-5/3)^7 mod 17 =", pow(-5 * inv, 7, 17), " (-5/3)^3 mod 17 =", pow(-5 * inv, 3, 17))
c = {i: (comb(20, i) - comb(13, i - 7) * comb(20, 7)) for i in range(8, 21)}
print("c10 = (C(20,10) - C(13,3) C(20,7)) / 17 =", c[10] // 17, "mod 289:", (c[10] // 17) % 289, " v17(c_10 / 17):",
      sp.multiplicity(17, c[10] // 17) if c[10] else "inf", "; 17 | C(20,10) - C(13,3)C(20,7):", c[10] % 17 == 0)
rw = [x for x in G17.rows(Jp) if sorted(x[0]) == I][0]
print("row", rw)
