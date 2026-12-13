"""Hand steps for the four extra sets at 17 (Claude 2026-12-13), exact arithmetic.
(a) J1 rows whose two-cluster search ends with no nonconstant term of weight <= 20: need v(f(1)/17) = 1 exactly,
    i.e. f(1) at the indicators is not divisible by 17^3.
(b) J2, small centroid, u a primitive cube root of unity: y9 = y17 = 1, J slots = c, y7 = u + (1-u)c + O(17),
    y15 = u^2 + (1-u^2)c + O(17). Need b7 a unit (so v(c) = v(y12) = 1/10 or y12 = 0), and in
    L = (f(1) - N17(1))/17 the coefficient of y12 = 0 and that of c != 0 mod 17.
(c) J2, small centroid, u = 0: q = y7, c = w q, y12 = x q, y15 = y q. Scaled H = 12w - 6 + 7wz + 3z^2 - (2w-3)z^10
    rederived from (4); d > t impossible; L through q^2: constant, linear vanish, quadratic 2 + 13w + 5w^2 + 3y^2 - 6wy;
    with H(w;w) = 0, w != 0 and y in {0} u roots of H(z;w): only w = 1, and z = 1 is a simple root of H(z;1).
"""

from math import comb

import flint
import sympy as sp

m = 7


def rec(Y):
    """b_i (i = 7..20) by (1), Y: k -> witness (sympy), k = 7..19."""
    b = {20: sp.Integer(1)}
    for k in range(19, m - 1, -1):
        b[k] = sp.expand(
            -sum(comb(20 - k, i - k) * b[i] * Y[k] ** (i - k) for i in range(k + 1, 21))
        )
    return b


mul = {
    i: (comb(20, i) - (comb(3, i - 17) if i >= 17 else 0)) // 17 for i in range(m, 21)
}

print("(a) J1 rows: f(1) mod 17^3 at the indicators")
J1 = (7, 12, 13, 14, 17, 18)
for bits in [
    "1000111101",
    "1001111101",
    "1111111100",
    "1010011101",
    "1010011111",
    "1010111110",
    "1110011100",
    "1110111100",
]:
    I = [k for k, bt in zip(range(m, 17), bits) if bt == "1"]
    Y = {k: (1 if k in I else 0) for k in range(m, 17)}
    Y.update({17: 1, 18: 1, 19: 1})
    b = rec({k: sp.Integer(v) for k, v in Y.items()})
    f1 = sum(comb(20, i) * b[i] for i in range(m, 21))
    print(
        "  ", bits, "f(1) mod 17^2 =", f1 % 289, " f(1)/289 mod 17 =", (f1 // 289) % 17
    )

print("(b) J2 small centroid, u != 0")
c, y12, y7, y15, U = sp.symbols("c y12 y7 y15 U")
J2 = (8, 10, 11, 13, 14, 16, 18)
Y = {k: c for k in J2}
Y.update({7: y7, 9: sp.Integer(1), 12: y12, 15: y15, 17: sp.Integer(1), 19: c})
b = rec(Y)
assert sp.expand(b[19] + c) == 0 and sp.expand(b[18] - c**2) == 0
L = sp.expand(sum(mul[i] * b[i] for i in range(m, 21)))
F = flint.fq_default_ctx(17, 2)
PR = flint.fq_default_poly_ctx(F)
for u in [r_ for r_, e in (PR.gen() ** 3 - 1).roots() if r_ != 1]:
    # reduce mod 17 with U -> u; work with sympy polynomial in c, y12 over Z[U], then evaluate coefficients in F17^2
    Ls = sp.expand(L.subs({y7: U + (1 - U) * c, y15: U**2 + (1 - U**2) * c}))
    P = sp.Poly(Ls, c, y12)

    def coef(mono):
        e = P.coeff_monomial(mono)
        ue = sp.Poly(e, U) if e != 0 else None
        if ue is None:
            return F(0)
        return sum(
            (
                F(int(cf) % 17) * u ** int(deg[0])
                for deg, cf in zip(ue.monoms(), ue.coeffs())
            ),
            F(0),
        )

    b7 = sp.Poly(sp.expand(b[7].subs({y7: U, y15: U**2, c: 0, y12: 0})), U)
    b7v = sum(
        (F(int(cf) % 17) * u ** int(dg[0]) for dg, cf in zip(b7.monoms(), b7.coeffs())),
        F(0),
    )
    print(
        "   u =",
        u,
        " b7 mod 17 =",
        b7v,
        " L const =",
        coef(1),
        " coeff c =",
        coef(c),
        " coeff y12 =",
        coef(y12),
    )

print("(c) J2 small centroid, u = 0")
A = {i: (comb(20, i) // 17) % 17 for i in range(m, 17)}
w, z, x, y, q = sp.symbols("w z x y q")
a = {9: 1}
a[8] = -comb(12, 1) * a[9] * w
a[7] = sp.expand(-(comb(13, 1) * a[8] * 1 + comb(13, 2) * a[9] * 1))
h = sp.expand(sum(A[i] * a[i] * z ** (i - 7) for i in (7, 8, 9)))
Dw = sp.expand(h.subs(z, 1))
H = sp.expand(h - Dw * z**10)
Hc = sp.Poly(H, z, w, modulus=17)
print("   H mod 17:", Hc.as_expr())
assert sp.Poly(
    H - (12 * w - 6 + 7 * w * z + 3 * z**2 - (2 * w - 3) * z**10), z, w, modulus=17
).is_zero
print(
    "   A8 - 13 A7 mod 17 =", (A[8] - 13 * A[7]) % 17, "(nonzero: pivot 8 impossible)"
)
# d > t: D = 0 forces 2w - 3 = 0, w = 10; then h(w;w) must vanish
print(
    "   d > t: w = 3/2 =",
    (3 * pow(2, -1, 17)) % 17,
    ", h(w;w) mod 17 =",
    sp.expand(h.subs({z: w}).subs(w, 10)) % 17,
)
Y = {k: c for k in J2}
Y.update({7: q, 9: sp.Integer(1), 12: x * q, 15: y * q, 17: sp.Integer(1), 19: c})
b = rec(Y)
L = sp.expand(sum(mul[i] * b[i] for i in range(m, 21)).subs(c, w * q))
PL = sp.Poly(L, q)
for k in range(3):
    print(
        "   L coefficient q^%d mod 17:" % k,
        sp.Poly(PL.coeff_monomial(q**k), w, x, y, modulus=17).as_expr()
        if PL.coeff_monomial(q**k) != 0
        else 0,
    )
Q2 = sp.Poly(PL.coeff_monomial(q**2), w, x, y, modulus=17)
assert (
    Q2 - sp.Poly(2 + 13 * w + 5 * w**2 + 3 * y**2 - 6 * w * y, w, x, y, modulus=17)
).is_zero
# solve: w with H(w;w) = 0, w != 0; y in {0} u roots of H(z;w); quadratic must vanish
Hww = sp.Poly(sp.expand(H.subs(z, w)), w, modulus=17)
R17 = flint.fmpz_mod_poly_ctx(17)
fw = R17([int(cf) % 17 for cf in reversed(Hww.all_coeffs())])
print("   H(w;w) factors mod 17:", [(g.degree(), e) for g, e in fw.factor()[1]])
from math import lcm

hits = []
for g, e in fw.factor()[1]:
    k = g.degree()
    while True:
        Fk = flint.fq_default_ctx(17, k)
        Pk = flint.fq_default_poly_ctx(Fk)
        wv = Pk([Fk(int(cf)) for cf in g.coeffs()]).roots()[0][0]
        Hz = Pk(
            [Fk(int(cf) % 17) for cf in reversed(sp.Poly(H.subs(w, 0), z).all_coeffs())]
        )  # placeholder
        Hcoef = [sp.Poly(H, z).coeff_monomial(z**j) for j in range(11)]
        Hz = Pk(
            [
                sum(
                    (
                        Fk(int(cf) % 17) * wv ** int(dg[0])
                        for dg, cf in zip(
                            sp.Poly(hc, w).monoms(), sp.Poly(hc, w).coeffs()
                        )
                    ),
                    Fk(0),
                )
                if hc != 0
                else Fk(0)
                for hc in Hcoef
            ]
        )
        need = lcm(*[gg.degree() for gg, ee in Hz.factor()[1]])
        if need == 1:
            break
        k *= need
    if wv == 0:
        continue
    ys = [Fk(0)] + [r_ for r_, ee in Hz.roots()]
    for yv in ys:
        val = Fk(2) + Fk(13) * wv + Fk(5) * wv**2 + Fk(3) * yv**2 - Fk(6) * wv * yv
        if val == 0:
            hits.append((str(wv), str(yv), k))
    if wv == 1:
        print("   at w = 1: H'(1) =", Hz.derivative()(Fk(1)))
print("   (w, y) solutions of the quadratic:", hits)
