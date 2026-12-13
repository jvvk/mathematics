"""Check 21 facts (Claude 2026-12-13). D = 0 tuple: y7 = y8 = y10 = q exactly, y9 = 0. (a) f(q)/q^11 as a linear form in
b11, b12, b13, ... (low b's by (1) with these exact witnesses): the multipliers of b11, q b12, q^2 b13 (Codex: 209, 2, 2
mod 361, 19, 19), and of the top terms. (b) eighth-root test data and linear forms on the outer scale."""
from math import comb
import sympy as sp
q = sp.Symbol("q")
B = {i: sp.Symbol(f"b{i}") for i in range(11, 21)}
b = dict(B)
y = {10: q, 9: sp.Integer(0), 8: q, 7: q}
for k in (10, 9, 8, 7):
    b[k] = sp.expand(-sum(comb(20 - k, i - k) * b[i] * y[k] ** (i - k) for i in range(k + 1, 21)))
f = sp.expand(sum(comb(20, i) * b[i] * q**i for i in range(7, 21)))
g = sp.expand(f / q**11)
for i, sh in ((11, 0), (12, 1), (13, 2), (14, 3), (19, 8), (20, 9)):
    c = sp.Poly(g.coeff(B[i]), q)
    lead = c.coeff_monomial(q**sh)
    lower = [c.coeff_monomial(q**j) for j in range(sh)]
    print(f"b{i}: coefficient of q^{sh} = {lead} (mod 361: {lead % 361}, mod 19: {lead % 19}); lower powers {lower}")
