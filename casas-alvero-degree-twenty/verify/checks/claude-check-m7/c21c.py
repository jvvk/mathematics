"""Check 21, the homogeneous branch at 19 (D = 0, tuple (x8,x9,x10) = (1,0,1), y7 = y8 = y10 = q, y9 = 0), finite
facts of NOTE_CORE Check 21 recomputed with own code (Claude 2026-12-13).
Indices 3, 4, 10 = J {11,13,16,18}, {11,14,15,16}, {11,12,15,16,17}. Labels of inner witnesses: roots of z h(z),
h = 5z^4 + 2z^3 + 16z + 15. Outer witnesses (valuation t = 1/8 < d): ratios are eighth roots of unity."""

from itertools import product
from math import comb

import flint
import sympy as sp

from engine import Epoly, Field
from lift7 import LAB, labels_ok

P = 19
SETS = {3: [11, 13, 16, 18], 4: [11, 14, 15, 16], 10: [11, 12, 15, 16, 17]}
Fl = Field(6)  # contains mu_8 (degree 2) and the roots of h = 5(z - 1)(cubic) (degree 3)
F = Fl.F
hpol = Fl.poly([15, 16, 0, 2, 5])
hroots = [x for x, e in hpol.roots()]
assert len(hroots) == 4 and all(e == 1 for _, e in hpol.roots())
ZH = [F(0)] + hroots
mu8 = [x for x, e in Fl.poly([-1] + [0] * 7 + [1]).roots()]
assert len(mu8) == 8
print("h roots (simple, 4):", hroots, " h(1) =", hpol(F(1)), " h(0) =", hpol(F(0)))

# linear forms of E per index (engine.Epoly) restricted to slots >= 10
LIN = {}
for idx, J in SETS.items():
    V, E = Epoly(J, 7)
    LIN[idx] = {
        V[n]: c for mm, c in E.items() if sum(mm) == 1 for n in range(len(V)) if mm[n]
    }
print("linear forms:", LIN)

# C1: outer slots in the high linear support (not 10): sum c_k zeta_k = 0 with zeta_k in mu8 (or coinciding)
for idx in (3, 4, 10):
    hi = [k for k in LIN[idx] if k != 10]
    sols = []
    for S in range(1, 2 ** len(hi)):
        sub = [k for i, k in enumerate(hi) if S >> i & 1]
        for z in product(mu8, repeat=len(sub)):
            if z[0] != F(1):
                continue  # normalise the first outer ratio to 1
            if sum((F(LIN[idx][k]) * zz for k, zz in zip(sub, z)), F(0)) == 0:
                sols.append((sub, [str(x) for x in z]))
    print(f"C1 index {idx}: outer linear cancellations {sols}")

# C2: pure outer quadratic 10 x12^2 - 2 x17^2 (index 4): (x12/x17)^2 = 1/5, so (x12/x17)^8 = 5^-4
print("C2: 5^4 mod 19 =", pow(5, 4, 19), " (must be != 1)")

# C3: index 4, d = 1/4, inner 12, 13 with labels a, b: coefficient 15 - 14b + 112ab - 56a^2 (recomputed below)
q, a_, b_ = sp.symbols("q a b")
Bs = {i: sp.Symbol(f"B{i}") for i in range(11, 21)}
bb = dict(Bs)
yy = {13: q * b_, 12: q * a_}
for k in (13, 12):
    bb[k] = sp.expand(
        -sum(comb(20 - k, i - k) * bb[i] * yy[k] ** (i - k) for i in range(k + 1, 21))
    )
# multipliers of q b12, q^2 b13, q^3 b14 in f(q)/(19 q^11) mod 19 (c21b.py): 2, 2, 15
coef = sp.expand(2 * bb[12] / q**2 + 2 * q * bb[13] / q**2 + 15 * q**3 * Bs[14] / q**3)
c3 = sp.Poly(
    sp.expand(coef.subs({Bs[i]: 0 for i in (15, 16, 17, 18, 19, 20)}).subs(q, 0)),
    Bs[14],
)
form = sp.expand(c3.coeff_monomial(Bs[14]))
print(
    "C3 order-3d coefficient / B14 (q -> 0):",
    form,
    "; Codex 15 - 14b + 112ab - 56a^2, difference mod 19:",
    sp.Poly(
        form - (15 - 14 * b_ + 112 * a_ * b_ - 56 * a_**2), a_, b_, modulus=19
    ).as_expr(),
)
fpoly = sp.Poly(form, a_, b_)
c3sol = [
    (str(x), str(y))
    for x in ZH
    for y in ZH
    if sum((F(int(c) % 19) * x**e1 * y**e2 for (e1, e2), c in fpoly.terms()), F(0)) == 0
]
print("C3 solutions (a, b) in roots of zh:", c3sol)

# 5-adic labels: classes of equal witnesses, zeros
LABF = [(c0, s) for c0, s in LAB if not (s[0] == 0 and s[1] == 0 and s[2] == 0)]


def lab_ok(idx, cls, zeros):
    labs = [(c0, s) for c0, s in LABF if all(s[i - 7] == c0 for i in SETS[idx])]
    return labels_ok(set(zeros), cls, labs)


print(
    "C3 5-adic: index 4 with y7=y8=y10=y12=y13 (y9 = 0):",
    lab_ok(4, [[7, 8, 10, 12, 13]], [9]),
)

# C6: linear condition at scale q (inner labels): only all ones on the support (x10 = 1)
for idx in (3, 4, 10):
    hi = [k for k in LIN[idx] if k != 10]
    sols = [
        z
        for z in product(ZH, repeat=len(hi))
        if F(LIN[idx][10]) + sum((F(LIN[idx][k]) * zz for k, zz in zip(hi, z)), F(0))
        == 0
    ]
    print(
        f"C6 index {idx}: inner solutions on {hi}: {[[str(x) for x in s] for s in sols]}"
    )
print(
    "C6 5-adic: index 3 y15 = y10 (= q):",
    lab_ok(3, [[7, 8, 10, 12, 15, 17]], [9]),
    "; index 4 y13 = y18 = q:",
    lab_ok(4, [[7, 8, 10, 13, 18]], [9]),
)

# C5: h(1/8) != 0
print("C5: h(1/8) =", hpol(F(pow(8, -1, 19))))

# C7: index 10, d = 1/7: y7=y8=y10=y14=y18 = q, y9 = y13 = 0, J at 1: gcd of g(q) = f(q)/q^7 and f(1) in Z[q] mod 19
J = SETS[10]
y = {k: (1 if k in J else 0) for k in range(7, 19)}
y.update({7: q, 8: q, 10: q, 14: q, 18: q, 9: 0, 13: 0})
b = {20: sp.Integer(1), 19: sp.Integer(-1)}
for k in range(18, 6, -1):
    b[k] = sp.expand(
        -sum(
            comb(20 - k, i - k) * b[i] * sp.sympify(y[k]) ** (i - k)
            for i in range(k + 1, 21)
        )
    )
fx = lambda x: sp.expand(sum(comb(20, i) * b[i] * x**i for i in range(7, 21)))
gq = sp.expand(fx(q) / q**7)
f1 = fx(sp.Integer(1))
G1 = flint.nmod_poly([int(c) % 19 for c in sp.Poly(gq, q).all_coeffs()[::-1]], 19)
G2 = flint.nmod_poly([int(c) % 19 for c in sp.Poly(f1, q).all_coeffs()[::-1]], 19)
print(
    "C7: gcd(g(q), f(1)) mod 19 =",
    G1.gcd(G2),
    "; over Q:",
    sp.gcd(sp.Poly(gq, q), sp.Poly(f1, q)),
)
