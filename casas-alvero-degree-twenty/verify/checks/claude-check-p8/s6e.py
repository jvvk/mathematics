"""PROOF8 Section 6 special row, d >= 1/2 branch: alpha^2 = -6 determinant, d = 1 residue table. Claude 2026-12-12.
Exact arithmetic in Z[a]/(a^2+6) (a = lift of the residue of u), then reduction mod 17."""
from math import comb
import sympy as sp
exec(open("s6b.py").read().split("\nfor n, rows in ROWS.items():\n")[0])
a, u, z = sp.symbols("a u z"); A = {i: comb(20, i) // 17 for i in range(8, 17)}
def h(k):  # contribution of b_k (y9 = y11 = 0, y8 = q, y10 = u q), derived: b10/q^2, b8/q^4 recursion
    B = -comb(10, k - 10) * u ** (k - 10)
    return A[8] * (-comb(12, k - 8) - 66 * B) + A[10] * B * z ** 2 + A[k] * z ** (k - 8)
# independent derivation of h12, h13 from the recursion with symbols, to check the closed form
q, be, g = sp.symbols("q beta gamma")   # beta = b13/b12, gamma = b14/b12 (b12 = 1)
bb = {12: 1, 13: be, 14: g}
b11 = 0; b10 = -(comb(10, 2) * bb[12] * (u*q) ** 2 + comb(10, 3) * bb[13] * (u*q) ** 3 + comb(10, 4) * bb[14] * (u*q) ** 4)
b9 = 0; b8 = -(comb(12, 2) * b10 * q ** 2 + comb(12, 4) * bb[12] * q ** 4 + comb(12, 5) * bb[13] * q ** 5 + comb(12, 6) * bb[14] * q ** 6)
fs = sp.expand((A[8] * b8 * (q*z) ** 8 + A[10] * b10 * (q*z) ** 10 + A[12] * (q*z) ** 12 + A[13] * be * (q*z) ** 13) / (q ** 12 * z ** 8))
c0 = sp.expand(fs.subs(q, 0)); c1 = sp.expand(sp.diff(fs, q).subs(q, 0))
print("closed form h12 matches recursion:", sp.expand(c0 - h(12)) == 0, "; h13:", sp.expand(c1 - be * h(13)) == 0)
def red(e):  # reduce polynomial in a modulo a^2 + 6, integer coefficients
    return sp.expand(sp.rem(sp.expand(e), a ** 2 + 6, a))
def m17(e): return sp.Poly(red(e), a, domain=sp.ZZ).set_modulus(17).as_expr()
h12 = h(12); h13 = h(13)
v12 = [red(h12.subs({z: 1}).subs(u, a)), red(h12.subs(z, u).subs(u, a))]
print("h12 at (z=1,u=a),(z=u=a):", v12, " divisible by 17:", all(sp.Poly(x, a).coeffs() and all(c % 17 == 0 for c in sp.Poly(x, a).coeffs()) for x in v12))
print("  /17 mod 17:", [m17(x / 17) for x in v12])
d12 = [m17(sp.diff(h12.subs(z, 1), u).subs(u, a)), m17(sp.diff(h12.subs(z, u), u).subs(u, a))]
v13 = [m17(h13.subs(z, 1).subs(u, a)), m17(h13.subs(z, u).subs(u, a))]
print("d/du h12 mod 17:", d12, "  h13 vector:", v13)
det = m17(d12[0] * v13[1] - d12[1] * v13[0]); print("determinant:", det, " (PROOF8: 10a+7)")
# beta = b13/b12 mod 17, E0/17, f'(1)/17 for the row at indices 2 and 11
I = [12, 13, 14, 16]
for n in (2, 11):
    J = REST[n][0]
    Y = {k: (1 if k in I else 0) for k in range(8, 17)}
    b = {20: 1, 19: -1, 18: 1, 17: -1}
    for k in range(16, 7, -1): b[k] = -sum(comb(20 - k, i - k) * b[i] * Y[k] ** (i - k) for i in range(k + 1, 21))
    E0 = sum(A[i] * b[i] for i in range(8, 17)) - 57
    fp1 = sum(i * comb(20, i) * b[i] for i in range(8, 21))
    beta = b[13] * pow(b[12], -1, 17) % 17
    print(f"index {n}: J {J} beta {beta} E0%17^2 {E0 % 289} E0/17 mod 17 {(E0 // 17) % 17} f'(1)/17 mod 17 {(fp1 // 17) % 17} (fp1%17={fp1 % 17})")
# solve h12' * e + beta * Q * h13 = -(h12/17) for e, Q = q/17 over F17[a]
e_, Q = sp.symbols("e Q")
sol = sp.solve([sp.expand(d12[0] * e_ + 12 * Q * v13[0] + m17(v12[0] / 17)), sp.expand(d12[1] * e_ + 12 * Q * v13[1] + m17(v12[1] / 17))], [e_, Q], dict=True)
# do the field arithmetic properly: work in GF(17^2)
import flint
F = flint.fq_default_ctx(17, 2); PR = flint.fq_default_poly_ctx(F)
al = [r for r, m in PR([F(6), F(0), F(1)]).roots()][0]
def toF(e):
    P = sp.Poly(red(e), a, domain=sp.ZZ); cs = P.all_coeffs()[::-1]
    return sum((F(int(c) % 17) * al ** i for i, c in enumerate(cs)), F(0))
M = [[toF(d12[0]), toF(12 * v13[0])], [toF(d12[1]), toF(12 * v13[1])]]
rhs = [-toF(m17(v12[0] / 17)), -toF(m17(v12[1] / 17))]
dt = M[0][0] * M[1][1] - M[0][1] * M[1][0]
Qv = (M[0][0] * rhs[1] - M[1][0] * rhs[0]) / dt
print("q/17 residue:", Qv, "; 8a+3 =", F(8) * al + F(3), " equal:", Qv == F(8) * al + F(3))
# quartic h12(z) at u = a: roots
quart = [toF(sp.Poly(h12.subs(u, a), z).coeff_monomial(z ** k)) for k in range(5)]
print("low quartic roots:", PR(quart).roots(), " (alpha =", al, ")")
vals = []
for i in (0, 30):
    for zz in [F(0), F(1), F(-1), al, -al]:
        vals.append(F(12 - i) - F(6) * Qv * zz)
print("ten residues:", vals, " all nonzero:", all(v != 0 for v in vals))
