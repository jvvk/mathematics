"""Check 19 Part B2 lifts (Claude, 2026-12-13). Index 17, J = {7,9,11,13,14,15,16}, s = 1/10, pivot y8 = q (Z8 = 1).
q-series over GF(19^k), 19 = unit * q^10, so arithmetic mod 19 is exact at the low orders used here.
Unknown series: the witnesses Z_k (k off J, not fixed) and A0 = 14 b7 / q^2. Equations, as q-series:
  Def  = 14 (b7/q) - q A0                        (b7 from the recursion; B7 = 38 = 0 mod 19, so b7 = 0 mod q)
  Eq   = E/q, E = -1 + sum A_i b_i                (E(0) = 0 mod 19)
  G_k  = A(Z_k) - Z_k^12 (20 - q Z_k)/(20 - q) A(1),  A(z) = A0 + A8 (b8/q) z + sum_{i>=9} A_i b_i q^(i-9) z^(i-7)
  G1_k = G_k / (Z_k - 1) for a witness that is the second root near a double root 1.
Order by order: the order-j coefficients of all unknowns enter the order-j residuals linearly (Def involves A0 only at
order j - 1, already fixed); solve the overdetermined linear system; inconsistency kills the branch."""

from math import comb

from lift3 import rref, solve_lin

P = 19
J = (7, 9, 11, 13, 14, 15, 16)
A = {i: (comb(20, i) // P) % P for i in range(7, 19)}


class Sys:
    def __init__(self, Fl, T):
        self.Fl, self.F, self.R, self.T = Fl, Fl.F, Fl.PR, T
        self.q = self.R.gen()
        self.prec = T + 4

    def c(self, n):
        return self.R(self.F(n % P))

    def ser(self, cs):
        return sum(
            (self.R(v) * self.q**i for i, v in enumerate(cs) if v != 0), self.R(0)
        )

    def bs(self, Y):
        """Y: slot -> q-series y_k (off J); J slots y = 1."""
        pr = self.prec
        b = {20: self.c(1), 19: self.c(-1)}
        for k in range(18, 6, -1):
            acc = self.R(0)
            yk = self.c(1) if k in J else Y[k]
            yp = self.c(1)
            for i in range(k + 1, 21):
                yp = yp.mul_low(yk, pr)
                acc += (self.c(comb(20 - k, i - k)) * b[i]).mul_low(yp, pr)
            b[k] = (-acc).truncate(pr)
        return b

    def coeffs(self, s, n):
        cs = s.coeffs() + [self.F(0)] * (n + 2)
        return cs[: n + 1]

    def divq(self, s):
        cs = s.coeffs() + [self.F(0)]
        assert cs[0] == 0, "not divisible by q"
        return self.R(cs[1:]) if len(cs) > 1 else self.R(0)

    def residuals(self, Zc, A0c, kinds):
        """Zc: slot -> coefficient list (fixed slots: [1]); returns dict name -> coefficient list (orders 0..T)."""
        pr, q, T = self.prec, self.q, self.T
        Z = {k: self.ser(v) for k, v in Zc.items()}
        Y = {k: (q * Z[k]).truncate(pr) for k in Z}
        b = self.bs(Y)
        A0 = self.ser(A0c)
        b8q = self.divq(b[8])
        out = {}
        out["Def"] = self.coeffs(
            (self.c(14) * self.divq(b[7]) - q * A0).truncate(pr), T
        )
        E = self.c(-1) + sum((self.c(A[i]) * b[i] for i in range(7, 19)), self.R(0))
        out["E/q"] = self.coeffs(self.divq(E.truncate(pr)), T)

        def Aof(z):
            acc = A0 + (self.c(A[8]) * b8q).mul_low(z, pr)
            zp = z.mul_low(z, pr)
            for i in range(9, 19):
                acc += (self.c(A[i]) * b[i]).mul_low(q ** (i - 9), pr).mul_low(zp, pr)
                zp = zp.mul_low(z, pr)
            return acc.truncate(pr)

        A1 = Aof(self.c(1))
        inv = (self.c(20) - q).inverse_series_trunc(pr)
        for k, kd in kinds.items():
            if kd == "fix":
                continue
            z = Z[k]
            if kd == "gen":
                g = Aof(z) - z.pow_trunc(12, pr).mul_low(
                    (self.c(20) - q.mul_low(z, pr)).mul_low(inv, pr), pr
                ).mul_low(A1, pr)
            else:  # 'div': G / (z - 1), exact polynomial identity
                acc = self.c(A[8]) * b8q
                for i in range(9, 19):
                    geo = sum((z.pow_trunc(t, pr) for t in range(i - 7)), self.R(0))
                    acc += (
                        (self.c(A[i]) * b[i]).mul_low(q ** (i - 9), pr).mul_low(geo, pr)
                    )
                g12 = sum((z.pow_trunc(t, pr) for t in range(12)), self.R(0))
                g13 = sum((z.pow_trunc(t, pr) for t in range(13)), self.R(0))
                top = (
                    (self.c(20) * g12 - q.mul_low(g13, pr))
                    .mul_low(inv, pr)
                    .mul_low(A1, pr)
                )
                g = acc - top
            out[f"G{k}"] = self.coeffs(g.truncate(pr), T)
        return out


def lift(S, res, a, kinds, T):
    """res: slot -> residue; a = A0 residue; kinds: slot -> fix/gen/div. Returns (status, order, detail)."""
    F = S.F
    Zc = {k: ([F(1)] if kinds[k] == "fix" else [res[k]]) + [F(0)] * T for k in res}
    A0c = [a] + [F(0)] * T
    unk = [k for k in res if kinds[k] != "fix"] + ["A0"]
    r0 = S.residuals(Zc, A0c, kinds)
    bad0 = {n: str(v[0]) for n, v in r0.items() if v[0] != 0}
    if bad0:
        return ("order 0 fails", 0, bad0)
    for j in range(1, T + 1):
        base = S.residuals(Zc, A0c, kinds)
        names = sorted(base)
        cols = []
        for u in unk:
            if u == "A0":
                A2 = A0c[:]
                A2[j] += F(1)
                Z2 = Zc
            else:
                Z2 = {k: v[:] for k, v in Zc.items()}
                Z2[u][j] += F(1)
                A2 = A0c
            rr = S.residuals(Z2, A2, kinds)
            cols.append([rr[n][j] - base[n][j] for n in names])
        M = [[cols[c][i] for c in range(len(unk))] for i in range(len(names))]
        x, ker = solve_lin(M, [-base[n][j] for n in names], F, len(unk))
        if x is None:
            R_, piv = rref([row + [-base[n][j]] for row, n in zip(M, names)], F)
            return (
                "inconsistent",
                j,
                {
                    "rank": len([p for p in piv if p < len(unk)]),
                    "unknowns": unk,
                    "equations": names,
                },
            )
        if ker:
            return ("underdetermined", j, {"kernel": len(ker), "unknowns": unk})
        for c, u in enumerate(unk):
            if u == "A0":
                A0c[j] += x[c]
            else:
                Zc[u][j] += x[c]
    fin = S.residuals(Zc, A0c, kinds)
    assert all(all(v == 0 for v in fin[n][: T + 1]) for n in fin)
    return (
        "survives",
        T,
        {
            "Z": {k: [str(v) for v in c[: T + 1]] for k, c in Zc.items()},
            "A0": [str(v) for v in A0c],
        },
    )


def split_field(coeffs, T):
    from math import lcm

    import flint

    from engine import Field
    R19 = flint.fmpz_mod_poly_ctx(P)
    d = 1
    for g, e in R19([c % P for c in coeffs]).factor()[1]:
        d = lcm(d, g.degree())
    Fl = Field(d)
    return Fl, Sys(Fl, T)


if __name__ == "__main__":
    T = 3
    # tuple 1: (x8, x10, x12, x18, a) = (1, 0, 6, 8, 0); H = a + 144 z + 60 z^2 - (a + 204) z^12
    Hc = lambda a: [a, 144, 60] + [0] * 9 + [-(a + 204)]
    Fl, S = split_field([0] + Hc(0), T)
    F = Fl.F
    rts = Fl.poly(Hc(0)).roots()
    print("tuple 1: H roots", [(str(r), e) for r, e in rts], "field degree", F.degree())
    for x17, e in rts:
        res = {8: F(1), 10: F(0), 12: F(6), 18: F(8), 17: x17}
        kinds = {8: "fix", 10: "gen", 12: "gen", 18: "gen", 17: "gen"}
        if x17 == F(1):
            kinds[17] = "fix"  # simple root 1: y17 = y8 = q
        print("  x17 =", x17, "->", lift(S, res, F(0), kinds, T)[:2], flush=True)
    # double case: x8 = x10 = x12 = x18 = 1, a = 8, 1 double in H; y10 = y8, y18 the second root near 1 (div),
    # y12 = y8 (fix) or y12 = y18 (div); y17 a root of H, = y8 if its residue is 1 (y17 != y18 by the labels)
    Hd = Hc(8)
    Fl, S = split_field(Hd, T)
    F = Fl.F
    rts = Fl.poly(Hd).roots()
    print("double case: H roots", [(str(r), e) for r, e in rts], "field degree", F.degree())
    assert dict((str(r), e) for r, e in rts)["1"] == 2
    for k12 in ("fix", "div"):
        for x17, e in rts:
            res = {8: F(1), 10: F(1), 12: F(1), 18: F(1), 17: x17}
            kinds = {8: "fix", 10: "fix", 12: k12, 18: "div", 17: "fix" if x17 == F(1) else "gen"}
            st = lift(S, res, F(8), kinds, T)
            print("  y12", "= y8" if k12 == "fix" else "= y18", " x17 =", x17, "->", st[:2],
                  st[2] if st[0] == "survives" else "", flush=True)
