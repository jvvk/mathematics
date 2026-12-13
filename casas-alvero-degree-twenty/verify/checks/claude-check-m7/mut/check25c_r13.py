"""Check 25 (Claude 2026-12-13, own code; Codex's depth17/q30/quad17/safeguards not used).

D = 0, d >= 1/2, row I = {12,13,14,16}, r = 12 at 17. Scaled root equation through valuation below 3/2 (top term
Ds of valuation 5d - 1 >= 3/2 and q^2 terms omitted; b13/b12 = 12 + O(17) gives an O(17 q) error):
  F(Z) = sum_{i=7}^{12} A_i beta_i Z^(i-7) + 12 A_13 q Z^6,  beta from (1) with 12q at slot 13.
Unknowns: non-pivot distinct nonzero roots and q; equations: F at every distinct root, divided differences for a
second root at a double residue. Lifts: residues as integers (the quadratic orbit in Z[u]/(u^2+4u-2)). The residual
F(lift)/17, the Jacobian mod 17. Invertible -> d >= 1 (else v(q) >= min(1, 2d) > d) and R = q/17 mod 17.
Pivot 10 (x11 = -3): y8 = y9 = 0, slot 7 enters at valuation >= 3, so beta_7..9 = 0; equations at 1 and Z11.
E test at valuation one: C + 6 R (x11 - x15) = 0 with x15 a root of zH, C = E(0)/17 = 12 (index 12) or
12 + 5 * (delta13^2/17) = 12 - 5 * 6 = 16 (index 2: 13 not in J so y13 != 1, delta13^2/17 = -bbar' = -6).
"""

import itertools
from math import comb

import sympy as sp

from low17 import hpoly, z

P = 17
A = {i: comb(20, i) // P for i in range(7, 17)}
q = sp.Symbol("q")
u = sp.Symbol("u")
MU = u**2 + 4 * u - 2
Y = sp.Symbol("Y")


def red(e, mod):
    """Reduce an expression in u (and integers) modulo MU and mod."""
    e = sp.expand(e)
    if e.has(u):
        e = sp.Poly(e, u).rem(sp.Poly(MU, u)).as_expr()
    p = sp.Poly(e, u) if e.has(u) else None
    if p is None:
        return sp.Integer(int(e) % mod)
    return sp.expand(sum((int(c) % mod) * u**k for (k,), c in p.terms()))


def is_zero_mod(e, mod) -> bool:
    return red(e, mod) == 0


def F_poly(Zs: dict, low: int) -> sp.Expr:
    beta = {12: sp.Integer(1)}
    for k in range(11, low - 1, -1):
        beta[k] = sp.expand(
            -sum(
                comb(20 - k, i - k) * beta[i] * Zs[k] ** (i - k)
                for i in range(k + 1, 13)
            )
            - comb(20 - k, 13 - k) * 11 * q * Zs[k] ** (13 - k)
        )
    for k in range(7, low):
        beta[k] = sp.Integer(0)
    return sp.expand(
        sum(A[i] * beta[i] * Y ** (i - 7) for i in range(7, 13)) + A[13] * 11 * q * Y**6
    )


def solve_mod17(M, rhs):
    """Solve M x = rhs over F17 or F17[u]/MU (2x2 field arithmetic via sympy over the extension)."""
    n = M.shape[0]
    if not any(c.has(u) for c in list(M) + list(rhs)):
        Mi = sp.Matrix(M).applyfunc(lambda c: int(c) % P)
        det = int(Mi.det()) % P
        if det == 0:
            return None, 0
        return (Mi.inv_mod(P) * sp.Matrix(rhs)).applyfunc(lambda c: int(c) % P), det

    # extension: Gaussian elimination with inverses in F17[u]/MU
    def inv(a):
        a = red(a, P)
        if a == 0:
            return None
        s, _, g = sp.gcdex(sp.Poly(a, u, modulus=P), sp.Poly(MU, u, modulus=P))
        assert g.degree() == 0
        return red(s.as_expr() * pow(int(g.LC()), -1, P), P)

    Mx = [[red(M[i, j], P) for j in range(n)] + [red(rhs[i], P)] for i in range(n)]
    det = sp.Integer(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if Mx[r][c] != 0), None)
        if piv is None:
            return None, 0
        Mx[c], Mx[piv] = Mx[piv], Mx[c]
        det = red(det * Mx[c][c], P)
        iv = inv(Mx[c][c])
        Mx[c] = [red(v * iv, P) for v in Mx[c]]
        for r in range(n):
            if r != c and Mx[r][c] != 0:
                f = Mx[r][c]
                Mx[r] = [red(a - f * b, P) for a, b in zip(Mx[r], Mx[c])]
    return sp.Matrix([Mx[i][n] for i in range(n)]), det


def mult_in_zH(H, x) -> int:
    """Multiplicity of residue x (integer or expression in u) as a root of zH over F17 / F17[u]/MU."""
    Pz = sp.expand(z * H)
    mlt = 0
    cur = Pz
    while True:
        val = red(cur.subs(z, x), P)
        if val != 0:
            return mlt
        mlt += 1
        cur = sp.expand(sp.diff(cur, z) / mlt) if False else sp.expand(sp.diff(cur, z))
        if mlt > 4:
            return mlt


def analyse(name, lab: dict, pivot: int):
    """lab: residues for slots 7..11 (pivot slot has 1, slots below the pivot handled per the pivot rule)."""
    xs = {k: (sp.Integer(0) if k < pivot else sp.sympify(lab[k])) for k in range(7, 12)}
    h, D, a = hpoly(12, xs)
    assert is_zero_mod(D, P), (name, "D != 0")
    H = h
    low = max(7, pivot)
    slots = [k for k in range(low, 12)]
    groups = {}
    for k in slots:
        groups.setdefault(str(red(xs[k], P)), []).append(k)
    out = []
    # partitions: residue with multiplicity 2 may host two roots (pivot root fixed at Z = 1)
    choices = []
    for key, ks in groups.items():
        x = sp.sympify(key)
        mlt = mult_in_zH(H, x)
        if mlt == 1 or len(ks) == 1:
            choices.append([[ks]])
        else:
            assert mlt == 2, (name, key, mlt)
            opts = [[ks]]
            for bits in itertools.product((0, 1), repeat=len(ks)):
                if bits[0] == 0 and 1 in bits:
                    opts.append(
                        [
                            [k for k, b_ in zip(ks, bits) if b_ == 0],
                            [k for k, b_ in zip(ks, bits) if b_ == 1],
                        ]
                    )
            choices.append(opts)
    for combo in itertools.product(*choices):
        blocks = [blk for opt in combo for blk in opt]
        Zs, unknowns, x0, eqs_meta = {}, [], {}, []
        for blk in blocks:
            res = red(xs[blk[0]], P)
            if pivot in blk:
                var = sp.Integer(1)
            elif res == 0:
                var = sp.Integer(0)
            else:
                var = sp.Symbol("Z" + "_".join(map(str, blk)))
                unknowns.append(var)
                x0[var] = res
            for k in blk:
                Zs[k] = var
            eqs_meta.append((blk, var, res))
        for k in range(7, low):
            Zs[k] = sp.Integer(0)
        F = F_poly(Zs, low)
        pY = sp.Poly(F, Y)
        eqs = []
        byres = {}
        for blk, var, res in eqs_meta:
            if var == 0:
                continue
            byres.setdefault(str(res), []).append(var)
        for key, vs in byres.items():
            eqs.append(sp.expand(F.subs(Y, vs[0])))
            if len(vs) == 2:
                Za, Zb = vs
                eqs.append(
                    sp.expand(
                        sum(
                            c * sum(Za**j * Zb ** (n - 1 - j) for j in range(n))
                            for (n,), c in pY.terms()
                            if n >= 1
                        )
                    )
                )
        unknowns.append(q)
        x0[q] = 0
        assert len(eqs) == len(unknowns), (name, blocks, len(eqs), len(unknowns))
        sub0 = {v: x0[v] for v in unknowns}
        vals = [red(e.subs(sub0), P * P) for e in eqs]
        if not all(red(v, P) == 0 for v in vals):
            out.append((blocks, "residual not divisible by 17", None, None))
            continue
        rho = [red(sp.expand(v / P), P) for v in vals]
        M = sp.Matrix(
            [[red(sp.diff(e, v).subs(sub0), P) for v in unknowns] for e in eqs]
        )
        sol, det = solve_mod17(M, [-r for r in rho])
        if sol is None:
            out.append((blocks, "SINGULAR", M, rho))
            continue
        R = sol[-1]
        out.append((blocks, "invertible", R, (M, rho)))
    return H, out


ROWS = {
    "p7 (1,1,5,5)": ({7: 1, 8: 1, 9: 1, 10: 5, 11: 5}, 7),
    "p7 (1,-2,-2,-2)": ({7: 1, 8: 1, 9: -2, 10: -2, 11: -2}, 7),
    "p7 (-6,0,-6,0)": ({7: 1, 8: -6, 9: 0, 10: -6, 11: 0}, 7),
    "p7 (-6,-6,1,1)": ({7: 1, 8: -6, 9: -6, 10: 1, 11: 1}, 7),
    "p7 (-2,-2,6,6)": ({7: 1, 8: -2, 9: -2, 10: 6, 11: 6}, 7),
    "p7 (-7,-2,-2,-2)": ({7: 1, 8: -7, 9: -2, 10: -2, 11: -2}, 7),
    "p7 (u,2u,2u,u)": ({7: 1, 8: u, 9: 2 * u, 10: 2 * u, 11: u}, 7),
    "p10 x11=-3": ({10: 1, 11: -3}, 10),
}

if __name__ == "__main__":

    for name, (lab, piv) in ROWS.items():
        H, out = analyse(name, lab, piv)
        x11 = red(sp.sympify(lab[11]), P)
        roots15 = [x for x in range(P) if red(sp.expand(z * H).subs(z, x), P) == 0]
        print(
            f"{name}: H = {sp.Poly(H, z).as_expr() if not H.has(u) else '(over F17[u])'}  roots of zH in F17: {roots15}"
        )
        for blocks, status, R, extra in out:
            line = f"   blocks {blocks}: {status}"
            if status == "invertible":
                M, rho = extra
                line += f", R = q/17 = {R}; columns {[list(M[:, j]) for j in range(M.shape[1])]}, residual {rho}"
                for idx, C in (("i12", 12), ("i2", 16)):
                    if R.has(u) or sp.sympify(x11).has(u):
                        cands = [x15 for x15 in range(P)] + [x11]
                        hits = [
                            x15
                            for x15 in set(map(str, cands))
                            if red(C + 6 * R * (x11 - sp.sympify(x15)), P) == 0
                            and red(sp.expand(z * H).subs(z, sp.sympify(x15)), P) == 0
                        ]
                    else:
                        hits = [
                            x15
                            for x15 in roots15
                            if (C + 6 * int(R) * (int(x11) - x15)) % P == 0
                        ]
                    line += f" | {idx}: x15 passing {hits}"
            elif status == "SINGULAR":
                M, rho = R, extra
                line += f" M = {M.tolist()} residual {rho}"
            print(line, flush=True)
