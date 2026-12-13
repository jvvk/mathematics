"""Check 19, index 17: J = {7,9,11,13,14,15,16}, prime 19 (Claude, 2026-12-13).
Exact integer polynomials b_i in the off-J witnesses (J slots y = 1, centroid 1, b20 = 1, b19 = -1)."""
import sympy as sp
from math import comb
from itertools import product
J = (7, 9, 11, 13, 14, 15, 16)
off = [k for k in range(7, 19) if k not in J]
y = {k: sp.Symbol(f"y{k}") for k in off}
b = {20: sp.Integer(1), 19: sp.Integer(-1)}
for k in range(18, 6, -1):
    yk = 1 if k in J else y[k]
    b[k] = sp.expand(-sum(comb(20 - k, i - k) * b[i] * yk ** (i - k) for i in range(k + 1, 21)))
E = sp.expand((sum(comb(20, i) * b[i] for i in range(7, 21))))
assert all(c % 19 == 0 for c in sp.Poly(E, *y.values()).coeffs())
E = sp.expand(E / 19)
z0 = {v: 0 for v in y.values()}
B = {i: int(b[i].subs(z0)) for i in range(7, 21)}
print("B7 mod 361 =", B[7] % 361, " B8 mod 19 =", B[8] % 19, " E(0) mod 19 =", int(E.subs(z0)) % 19)
def lin(p):
    P = sp.Poly(p, *y.values())
    return {k: int(P.coeff_monomial(y[k])) % 19 for k in off if P.coeff_monomial(y[k]) % 19}
print("linear part of b7 mod 19:", lin(b[7]), "  of E:", lin(E))
# first appearance (lowest total degree) of each off slot in b7 and E, with its pure-power coefficient
for name, p in (("b7", b[7]), ("E", E)):
    P = sp.Poly(p, *y.values()); out = {}
    for k in off:
        for d in range(1, 14):
            c = P.coeff_monomial(y[k] ** d)
            if c % 19:
                out[k] = (d, int(c) % 19); break
    print(name, "first pure power (degree, coeff mod 19):", out)

print("B mod 19:", {i: B[i] % 19 for i in range(7, 19)}, " B7 mod 361:", B[7] % 361, " E(0) mod 361:", int(E.subs(z0)) % 361)
PE = sp.Poly(E, *y.values()); Pb = sp.Poly(b[7], *y.values())
for name, P in (("b7", Pb), ("E", PE)):
    for d in (1, 2):
        print(name, "degree", d, {tuple(off[j] for j, e in enumerate(mm) for _ in range(e)): int(P.coeff_monomial(mm)) % 19
                                  for mm in P.monoms() if sum(mm) == d and P.coeff_monomial(mm) % 19})
import json
D = json.load(open("sieve7.json"))
labs = [(c0, s) for c0, s in D["labels"] if all(s[i - 7] == c0 for i in J)]
print("5-adic labels consistent with J:", len(labs))
for c0, s in labs: print("  ", c0, s)
