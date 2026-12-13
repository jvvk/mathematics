"""Check 24, pivot 7, d < 1 with a repeated label at slot 11 (Claude 2026-12-13, own code; Codex's ee17 not used).

Model (row I = {12,13,14,16}, r = 12, p = 17, near-zero block 7..11 and slot 15, pivot q = y7, Z_k = y_k / q):
  beta_12 = 1, beta_k = -sum_{k<i<=12} C(20-k,i-k) beta_i Z_k^(i-k) - C(20-k,13-k) * 12q * Z_k^(13-k)   (k = 11..7)
  F(Z) = sum_{i=7}^{12} A_i beta_i Z^(i-7) + A_13 * 12q * Z^6 - Ds * Z^10 * (1 - 3qZ)      (mod 17, mod q^2)
where 12 = b13/b12 and -3 = U'(0)/U(0) mod 17 at the indicator (checked in this file), Ds = -q^5 U(0)/(17 b12).
F(Z) = 0 at every distinct nonzero near-zero root; two roots at one residue use F(Za) and the divided difference.
Unknowns: the non-pivot distinct roots and Ds. Zeroth order: the residues and Ds = D. Solve the first-order
corrections with the Jacobian over F17; report whether it is invertible and the corrections.

Then the E tests (E = f(1)/17, forms from s17gen.Epoly, merged y15 = y11 when equal):
  (c) 11 and 15 distinct roots: E at order 2d is 6 (e11 - e15) (quadratic vanishes at the residues) -> must be 0.
  (d) y15 = y11: the cubic (weight 6) at the residues, with y10, y11 on the diagonal to first order, must vanish.
  (e) all-equal tuple: quadratic -(e10 - e11)^2 at order 4d with cubic gradient and quartic at the diagonal.
"""

import itertools
from math import comb

import sympy as sp

from low17 import hpoly, z

P = 17
A = {i: comb(20, i) // P for i in range(7, 17)}
q = sp.Symbol("q")
Ds = sp.Symbol("Ds")
Y = sp.Symbol("Y")

# indicator facts
I = {12, 13, 14, 16}
b = {20: 1, 19: -1, 18: 1, 17: -1}
for k in range(16, 6, -1):
    b[k] = -sum(
        comb(20 - k, i - k) * b[i] * (1 if k in I else 0) ** (i - k)
        for i in range(k + 1, 21)
    )
R13 = b[13] * pow(b[12], -1, P) % P
U1 = comb(20, 18) * b[18] * pow(comb(20, 17) * b[17], -1, P) % P
assert (R13, U1) == (12, 14), (R13, U1)

ROWS = {  # (x8, x9, x10, x11), D == 0 ?
    "D!=0 (-8,-8,-8,-8)": ((-8, -8, -8, -8), False),
    "D!=0 (1,0,1,1)": ((1, 0, 1, 1), False),
    "D=0 (1,1,5,5)": ((1, 1, 5, 5), True),
    "D=0 (1,-2,-2,-2)": ((1, -2, -2, -2), True),
    "D=0 (-6,0,-6,0)": ((-6, 0, -6, 0), True),
    "D=0 (-6,-6,1,1)": ((-6, -6, 1, 1), True),
    "D=0 (-2,-2,6,6)": ((-2, -2, 6, 6), True),
    "D=0 (-7,-2,-2,-2)": ((-7, -2, -2, -2), True),
}


def F_poly(Zs: dict) -> sp.Expr:
    """F as a polynomial in Y (the evaluation point) with coefficients in the unknowns; Zs[k] for k = 7..11."""
    beta = {12: sp.Integer(1)}
    for k in range(11, 6, -1):
        beta[k] = sp.expand(
            -sum(
                comb(20 - k, i - k) * beta[i] * Zs[k] ** (i - k)
                for i in range(k + 1, 13)
            )
            - comb(20 - k, 13 - k) * R13 * q * Zs[k] ** (13 - k)
        )
    F = (
        sum(A[i] * beta[i] * Y ** (i - 7) for i in range(7, 13))
        + A[13] * R13 * q * Y**6
        - Ds * Y**10 * (1 + U1 * q * Y)
    )
    return sp.expand(F)


def trunc(e: sp.Expr) -> sp.Expr:
    p = sp.Poly(sp.expand(e), q)
    return sum(c * q**k for (k,), c in p.terms() if k <= 1)


def mult_in_P(H: sp.Expr, x: int) -> int:
    Pz = sp.Poly(sp.expand(z * H), z, modulus=P)
    mlt = 0
    while Pz.eval(x % P) % P == 0 if not Pz.is_zero else False:
        Pz = (
            sp.Poly(sp.cancel(Pz.as_expr() / (z - x)), z, modulus=P)
            if False
            else Pz.quo(sp.Poly(z - x, z, modulus=P))
        )
        mlt += 1
    return mlt


def analyse(name: str, xs: tuple, Dzero: bool, verbose: bool = True):
    x8, x9, x10, x11 = (v % P for v in xs)
    lab = {7: 1, 8: x8, 9: x9, 10: x10, 11: x11}
    h, D, a = hpoly(
        12,
        {
            7: sp.Integer(1),
            8: sp.Integer(x8),
            9: sp.Integer(x9),
            10: sp.Integer(x10),
            11: sp.Integer(x11),
        },
    )
    H = h if Dzero else sp.expand(h - D * z**10)
    D = int(D) % P
    assert (D == 0) == Dzero, (name, D)
    mult = {v: mult_in_P(H, v) for v in set(lab.values()) | {0}}
    rep = mult[x11] >= 2
    print(f"{name}: D = {D}, multiplicities in zH: {mult}, x11 repeated: {rep}")
    if not rep:
        return
    assert mult[x11] == 2
    # slots at the double residue x11 (plus 15); the others: simple residues -> one root each (0 = exact zero if simple)
    dbl = [k for k in (7, 8, 9, 10, 11) if lab[k] == x11] + [15]
    simple = {}
    for k in (8, 9, 10, 11):
        if lab[k] != x11:
            assert mult[lab[k]] == 1, (name, k)
            simple.setdefault(lab[k], []).append(k)
    results = []
    # assign each double-residue slot to root 'a' or 'b'; both used; y10 != y15; slot 7 (if present) in 'a' (Z = 1)
    for bits in itertools.product("ab", repeat=len(dbl)):
        asg = dict(zip(dbl, bits))
        if set(bits) != {"a", "b"} or asg[10] == asg[15]:
            continue
        if 7 in asg and asg[7] != "a":
            continue
        if 7 not in asg and asg[dbl[0]] != "a":  # symmetry a <-> b
            continue
        Za = sp.Integer(1) if 7 in asg else sp.Symbol("Za")
        Zb = sp.Symbol("Zb")
        Zs = {7: sp.Integer(1)}
        unknowns, x0 = [], {}
        if Za != 1:
            unknowns.append(Za)
            x0[Za] = x11
        unknowns.append(Zb)
        x0[Zb] = x11
        rootvar = {}
        for v, ks in simple.items():
            if v == 1:
                for k in ks:
                    Zs[k] = sp.Integer(1)
                continue
            if v == 0:
                for k in ks:
                    Zs[k] = sp.Integer(0)
                continue
            s = sp.Symbol(f"S{v}")
            unknowns.append(s)
            x0[s] = v
            rootvar[v] = s
            for k in ks:
                Zs[k] = s
        for k, side in asg.items():
            if k <= 11:
                Zs[k] = Za if side == "a" else Zb
        unknowns.append(Ds)
        x0[Ds] = D
        F = F_poly(Zs)
        Fat = lambda t: sp.expand(F.subs(Y, t))
        # divided difference of F (as polynomial in Y) between Za and Zb
        pY = sp.Poly(F, Y)
        DD = sp.expand(
            sum(
                c * sum(Za**j * Zb ** (n - 1 - j) for j in range(n))
                for (n,), c in pY.terms()
                if n >= 1
            )
        )
        eqs = [Fat(sp.Integer(1))]  # pivot equation (Z7 = 1)
        if Za != 1:
            eqs.append(Fat(Za))
        eqs.append(DD)
        for v, s in rootvar.items():
            eqs.append(Fat(s))
        assert len(eqs) == len(unknowns), (len(eqs), len(unknowns))
        # zeroth order
        sub0 = {u: x0[u] for u in unknowns}
        res0 = [int(sp.expand(e.subs(q, 0).subs(sub0))) % P for e in eqs]
        Jm = sp.Matrix(
            [
                [sp.expand(sp.diff(e.subs(q, 0), u).subs(sub0)) for u in unknowns]
                for e in eqs
            ]
        ).applyfunc(lambda c: int(c) % P)
        det = int(Jm.det()) % P
        line = f"  assign {asg}: residual0 {res0}, det J = {det}"
        if any(res0) or det == 0:
            print(line + "  (no first-order solve)")
            results.append((asg, None))
            continue
        rhs = sp.Matrix(
            [-(int(sp.expand(sp.diff(e, q).subs(q, 0).subs(sub0))) % P) for e in eqs]
        )
        sol = (Jm.inv_mod(P) * rhs).applyfunc(lambda c: int(c) % P)
        e1 = dict(zip(unknowns, sol))
        line += (
            f", first corrections {{{', '.join(f'{u}: {e1[u]}' for u in unknowns)}}}"
        )
        print(line)
        results.append((asg, e1, Za, Zb, x0, Zs))
    return results, lab, H, x0 if results else None


if __name__ == "__main__":
    for name, (xs, Dz) in ROWS.items():
        analyse(name, xs, Dz)
