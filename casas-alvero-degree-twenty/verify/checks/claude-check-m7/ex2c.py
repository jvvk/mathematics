"""Check 25, singular tuple (-6,0,-6,0), index 2 (Claude 2026-12-13, own code). y9 = y11 = y15 = 0 exactly,
y8 = y10 = qV. d in [1/2, 1), so q^2 ~ 17: keep slot 13 (b13/b12 = 12) and slot 14 (b14/b12 = 14) in the scaled
recursion, i.e. beta_k gets -C(20-k,13-k) 12 q Z^(13-k) - C(20-k,14-k) 14 q^2 Z^(14-k), F gets 12 A13 q Z^6 + 14 A14 q^2 Z^7.
Omitted: q^3, 17 q, Ds (valuation >= 3/2). Substitute V = 11 + 6q + t (t = O(17)), take the left null vector w of the
ratio column, read q^2/17 = -(w.rho)/(w.Qv), then E/17 = C + 16 x10^2 (q^2/17) with C = 12 - 30 (index 2)."""
from math import comb
import sympy as sp
P = 17
A = {i: comb(20, i) // P for i in range(7, 17)}
I = {12, 13, 14, 16}
b = {20: 1, 19: -1, 18: 1, 17: -1}
for k in range(16, 6, -1):
    b[k] = -sum(comb(20 - k, i - k) * b[i] * (1 if k in I else 0) ** (i - k) for i in range(k + 1, 21))
r13, r14 = b[13] * pow(b[12], -1, P) % P, b[14] * pow(b[12], -1, P) % P
print("b13/b12, b14/b12 mod 17:", r13, r14)
# linear effect of the y13 displacement on b13 (index 2: 13 not in J): d b13 / d y13 at y13 = 1, indicator values
db13 = -sum(comb(7, i - 13) * (i - 13) * b[i] for i in range(14, 21))
print("d b13/d y13 at the indicator:", db13, "mod 17 =", db13 % P)
q, t, Y = sp.symbols("q t Y")
V = 11 + 6 * q + t
Zs = {7: sp.Integer(1), 8: V, 9: sp.Integer(0), 10: V, 11: sp.Integer(0)}
beta = {12: sp.Integer(1)}
for k in range(11, 6, -1):
    beta[k] = sp.expand(-sum(comb(20 - k, i - k) * beta[i] * Zs[k] ** (i - k) for i in range(k + 1, 13))
                        - comb(20 - k, 13 - k) * r13 * q * Zs[k] ** (13 - k) - comb(20 - k, 14 - k) * r14 * q**2 * Zs[k] ** (14 - k))
F = sp.expand(sum(A[i] * beta[i] * Y ** (i - 7) for i in range(7, 13)) + A[13] * r13 * q * Y**6 + A[14] * r14 * q**2 * Y**7)
eqs = [sp.expand(F.subs(Y, 1)), sp.expand(F.subs(Y, V))]
rho, col_t, col_q, Qv = [], [], [], []
for e in eqs:
    pe = sp.Poly(e, q, t)
    c = lambda i, j: int(pe.coeff_monomial(q**i * t**j))
    assert c(0, 0) % P == 0
    rho.append((c(0, 0) // P) % P); col_t.append(c(0, 1) % P); col_q.append(c(1, 0) % P); Qv.append(c(2, 0) % P)
print("residual rho:", rho, " ratio column:", col_t, " q column after V = 11 + 6q (must vanish):", col_q, " q^2 vector:", Qv)
w = (col_t[1], (-col_t[0]) % P)
wr, wq = (w[0] * rho[0] + w[1] * rho[1]) % P, (w[0] * Qv[0] + w[1] * Qv[1]) % P
Q217 = (-wr * pow(wq, -1, P)) % P
print("w =", w, " w.rho =", wr, " w.Qv =", wq, " q^2/17 =", Q217)
E17 = (12 - 30 + 16 * 36 * Q217) % P
print("E/17 = 12 - 30 + 16 * (-6)^2 * q^2/17 =", E17, "(nonzero: contradiction)" if E17 else "ZERO")
