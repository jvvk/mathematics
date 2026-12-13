"""Check 22 parts C-E (Claude 2026-12-13, own code): pivot 9 at 19, inner scale X = Z10 - 10, q = y9 = Q X^2.
X-series engine with the full recursion (1) from the top (b20 = 1, b19 = -1, J slots at 1), over F19 extensions;
multiples of 19 dropped (v(19) = 16 v(X)). Root equation of y = qZ with 19 eliminated through the root q:
  Psi(Z) = S(qZ)/S(q) - Z^19 (qZ - 20)/(q - 20),  S(x) = sum_{i=7}^{18} A_i b_i x^i;   E = f(1)/19 = S(1) - 1.
C. index 10 (x13 = 0, y14 = y18 = y10), index 3 tuples (1,1,0) and (0,0,1): the order-X term of E/q.
D. index 3, conjugate tuple (a, a, a^19): Q from Psi(10 + X), lifted roots near a, a^19, E/q through X^2 for every x14.
E. index 3, (0,0,1) with u = v = 11, inner labels 8, 1 (Q = 14): Newton in (u, Z12/X, Z15/X, Q) through X^4, E's first
   nonzero coefficient (Codex: 5 at X^5)."""

from itertools import product
from math import comb

from engine import Field

P = 19
A = {i: (comb(20, i) // P) % P for i in range(7, 19)}
import os

MUT = os.environ.get("MUT", "")
if MUT == "A12":  # mutant: wrong coefficient of b12 in f/19
    A[12] = (A[12] + 1) % P
J3, J10 = ((11, 13, 16, 18) if MUT != "J3" else (11, 13, 15, 18)), (11, 12, 15, 16, 17)


class XS:
    def __init__(self, Fl, N=70):
        self.Fl, self.F, self.R, self.N = Fl, Fl.F, Fl.PR, N
        self.X = self.R.gen()

    def c(self, a):
        return self.R(self.F(a) if isinstance(a, int) else a)

    def tr(self, s):
        return s.truncate(self.N)

    def bs(self, J, Y):
        """Y: slot -> series y_k (absent: 0); J slots at 1."""
        b = {20: self.c(1), 19: self.c(-1)}
        for k in range(18, 6, -1):
            acc = self.R(0)
            if k in J:
                for i in range(k + 1, 21):
                    acc += self.c(comb(20 - k, i - k) % P) * b[i]
            elif k in Y:
                yp = self.c(1)
                for i in range(k + 1, 21):
                    yp = yp.mul_low(Y[k], self.N)
                    acc += (self.c(comb(20 - k, i - k) % P) * b[i]).mul_low(yp, self.N)
            b[k] = self.tr(-acc)
        return b

    def S(self, b, y):
        acc, yp = self.R(0), self.c(1)
        for i in range(19):
            if i >= 7:
                acc += (self.c(A[i]) * b[i]).mul_low(yp, self.N)
            yp = yp.mul_low(y, self.N)
        return self.tr(acc)

    def val(self, s):
        co = s.coeffs()
        return next((i for i, t in enumerate(co) if t != 0), None)

    def shift(self, s, k):
        co = s.coeffs()[k:]
        return self.R(co) if co else self.R(0)

    def Psi(self, b, q, Z):
        Sq = self.S(b, q)
        v = self.val(Sq)
        num = self.shift(self.S(b, self.tr(q.mul_low(Z, self.N))), v)
        den = self.shift(Sq, v)
        t1 = num.mul_low(den.inverse_series_trunc(self.N - v), self.N - v)
        z19 = Z.pow_trunc(19, self.N)
        t2 = z19.mul_low(self.tr(q.mul_low(Z, self.N) - self.c(20)), self.N).mul_low(
            (q - self.c(20)).inverse_series_trunc(self.N), self.N
        )
        return self.tr(t1 - t2), v

    def T(self, b, y):
        """S(y)/y^7 = sum_{i=7}^{18} A_i b_i y^(i-7)."""
        acc, yp = self.R(0), self.c(1)
        for i in range(7, 19):
            acc += (self.c(A[i]) * b[i]).mul_low(yp, self.N)
            yp = yp.mul_low(y, self.N)
        return self.tr(acc)

    def Psi7(self, b, q, Z):
        """Psi(Z)/Z^7: the root equation with the 7-fold root at 0 removed (for inner roots Z = O(X))."""
        Tq = self.T(b, q)
        v = self.val(Tq)
        num = self.shift(self.T(b, self.tr(q.mul_low(Z, self.N))), v)
        t1 = num.mul_low(self.shift(Tq, v).inverse_series_trunc(self.N - v), self.N - v)
        z12 = Z.pow_trunc(12, self.N)
        t2 = z12.mul_low(self.tr(q.mul_low(Z, self.N) - self.c(20)), self.N).mul_low(
            (q - self.c(20)).inverse_series_trunc(self.N), self.N
        )
        return self.tr(t1 - t2), v

    def E(self, b):
        return self.tr(
            sum((self.c(A[i]) * b[i] for i in range(7, 19)), self.R(0)) - self.c(0 if MUT == "E0" else 1)
        )


def Epoly2(J):
    from engine import Epoly

    return Epoly(list(J), 7)


# ---------- C: order-X terms of E/q (leading data only) ----------
def partC():
    from engine import Epoly

    print(
        "C. index 10: F1 = 9 y10 + 3 y14 + 7 y18 = 19 y10 after the exact merges: identically 0 mod 19"
    )
    V, E = Epoly(list(J10), 7)
    # E/q = q F2(Z) + ... ; F2 at Z = (Z7, Z8, Z9, Z10, Z13) = (X u, X v, 1, 10 + X, X w) with Z14 = Z18 = Z10
    F2 = {mm: c for mm, c in E.items() if sum(mm) == 2}
    # dependence on u, v of the X-coefficient
    import sympy as sp

    Xs, us, vs, ws = sp.symbols("X u v w")
    Z = {
        7: Xs * us,
        8: Xs * vs,
        9: 1,
        10: 10 + Xs,
        13: Xs * ws,
        14: 10 + Xs,
        18: 10 + Xs,
    }
    tot = sum(
        c * sp.Mul(*[Z[V[n]] ** e for n, e in enumerate(mm)]) for mm, c in F2.items()
    )
    poly = sp.Poly(sp.expand(tot), Xs)
    print(
        "   index 10: F2 at labels mod 19 =",
        poly.coeff_monomial(1) % P,
        "; X-coefficient =",
        sp.Poly(poly.coeff_monomial(Xs), us, vs, ws, modulus=P).as_expr(),
        "(Codex: requires x13/X = 2)",
    )
    V3, E3 = Epoly(list(J3), 7)
    F1 = {
        V3[n]: c
        for mm, c in E3.items()
        if sum(mm) == 1
        for n in range(len(V3))
        if mm[n]
    }
    print("   index 3 linear form:", F1)
    for name, Z in (
        ("(1,1,0)", {10: 10 + Xs, 12: 1, 15: 1, 17: Xs * ws}),
        ("(0,0,1)", {10: 10 + Xs, 12: Xs * us, 15: Xs * vs, 17: 1}),
    ):
        lin = sp.expand(sum(F1[k] * Z.get(k, 0) for k in F1))
        p = sp.Poly(lin, Xs)
        print(
            f"   index 3 {name}: F1 constant {p.coeff_monomial(1) % P}, X-coefficient {sp.Poly(p.coeff_monomial(Xs), us, vs, ws, modulus=P).as_expr()}"
        )


if __name__ == "__main__":
    partC()


# ---------- inner branch points (u0, v0) and roots of z h* ----------
def hstar_coeffs(F, u, v):
    b = F(-12 * 110 % P) * v + F(66 * 100 % P) * v**2
    c0 = F(14) * (F(-13 % P) * b * u + F(-78 * 110 % P) * u**2 + F(286 * 100 % P) * u**3)
    return [c0, -b, F(550 % P), F(-1500 % P)], b


def branch_points(Fl):
    F = Fl.F
    pts = [(F(7), F(0))]
    for v, e in Fl.poly([-9 % P, 3, 9, -3 % P, 1]).roots():  # v^4 - 3v^3 + 9v^2 + 3v - 9 = (v - 11)(cubic)
        u = F(-9) * v**3 + F(2) * v**2 + F(-3) * v + F(1)
        pts.append((u, v))
    return pts


def partB6():
    Fl = Field(18)
    F = Fl.F
    pts = branch_points(Fl)
    print(f"B6. inner branch points (u, v): {len(pts)} (expect 1 + 4)")
    hits = []
    for u, v in pts:
        hc, b = hstar_coeffs(F, u, v)
        hp = Fl.poly(hc)
        assert hp(u) == 0 and (v == 0 or hp(v) == 0), "branch point not on h*"
        ss = [F(0)] + [r for r, e in hp.roots()]
        assert F(2) not in ss
        for a, c in product(ss, repeat=2):
            if F(15) + F(3) * a - c == 0:
                hits.append((str(u), str(v), str(a), str(c)))
    print("   (0,0,1): solutions of 15 + 3 w12 - w15 = 0 over roots of z h*:", hits, "(Codex: only u = v = 11, labels 8, 1)")


# ---------- D: conjugate tuple ----------
def coeffs(s, n):
    co = s.coeffs()
    return co[:n] + [None] * 0 + [co[0].__class__(0) if co else 0] * 0 + [0] * max(0, n - len(co))


def make_D(Fl, u0, v0, a, cc, t, pert=None):
    """Witness series for index 3, tuple (a, a, a^19), inner branch (u0, v0), x14 label t.
    pert: optional higher-order perturbations of the unknowns that Codex says do not matter through E/q degree 2."""
    F = Fl.F
    xs = XS(Fl, N=40)
    X, c = xs.X, xs.c
    pz = pert or {}
    Z7 = (c(u0) + pz.get("u", c(0)) * X) * X
    Z8 = (c(v0) + pz.get("v", c(0)) * X) * X

    def wit(Q, Za, Zc):
        q = Q * X**2
        Z = {7: Z7, 8: Z8, 9: c(1), 10: c(10) + X, 12: Za, 15: Za, 17: Zc}
        if t == a:
            Z[14] = Za
        elif t == cc:
            Z[14] = Zc
        elif t == F(10):
            Z[14] = Z[10]
        elif t == F(1):
            Z[14] = c(1)
        else:
            Z[14] = c(t) + pz.get("t", c(0)) * X
        Y = {k: xs.tr(q.mul_low(z_, xs.N)) for k, z_ in Z.items() if not z_.is_zero()}
        return q, Y

    def resid(Q, Za, Zc, at):
        q, Y = wit(Q, Za, Zc)
        b = xs.bs(J3, Y)
        ps, _ = xs.Psi(b, q, at)
        return [ps.coeffs()[i] if i < len(ps.coeffs()) else F(0) for i in range(4)], b

    def affine_root(g):
        r1, r2, r3 = g(F(1)), g(F(2)), g(F(3))
        assert r2 != r1, "not affine-solvable (singular)"
        assert r3 - r2 == r2 - r1, "residual not affine in the unknown"
        return F(1) - r1 / (r2 - r1)

    Qh = pz.get("Q", c(0)) * X  # Q1 X (+...) perturbation
    Q0 = affine_root(lambda s: resid(c(s) + Qh, c(a), c(cc), c(10) + X)[0][2])
    Q = c(Q0) + Qh
    Za, Zc = c(a), c(cc)
    for sweep in range(3):
        for k in (1, 2):
            sa = affine_root(lambda s: resid(Q, Za + c(s) * X**k, Zc, Za + c(s) * X**k)[0][k])
            Za = Za + c(sa) * X**k
            sc = affine_root(lambda s: resid(Q, Za, Zc + c(s) * X**k, Zc + c(s) * X**k)[0][k])
            Zc = Zc + c(sc) * X**k
    r10, b = resid(Q, Za, Zc, c(10) + X)
    ra, _ = resid(Q, Za, Zc, Za)
    rc, _ = resid(Q, Za, Zc, Zc)
    assert r10[:3] == [F(0)] * 3 and ra[:3] == [F(0)] * 3 and rc[:3] == [F(0)] * 3, (r10, ra, rc)
    E = xs.E(b)
    ec = [E.coeffs()[i] if i < len(E.coeffs()) else F(0) for i in range(5)]
    return Q0, ec


def partD():
    Fl = Field(30)
    F = Fl.F
    quad = [r for r, e in Fl.poly([12, 18, 1]).roots()]
    a = quad[0]
    cc = a**19
    assert cc == quad[1]
    print("D. conjugate tuple: lowest-form linear condition 150 + 2a + 2a^19 =", F(150) + F(2) * a + F(2) * cc)
    Hp = Fl.poly([1, 5] + [0] * 7 + [13])
    Rlab = [F(0)] + [r for r, e in Hp.roots()]
    assert len(Rlab) == 10
    rng = __import__("random").Random(7)
    res, insens = [], True
    for (u0, v0) in branch_points(Fl):
        for t in Rlab:
            Q0, ec = make_D(Fl, u0, v0, a, cc, t)
            # sensitivity: perturb Q1, inner corrections, x14 correction; E through X^4 must not move
            # each perturbation enters every y with a factor X^3 or more, so E through X^4 is affine in them:
            # invariance under each unit perturbation (plus one joint random one) proves independence
            for pert in [{k: Fl.PR(F(1))} for k in ("Q", "u", "v", "t")] + [
                {k: Fl.PR(F(rng.randrange(1, 19))) for k in ("Q", "u", "v", "t")}
            ]:
                Q0p, ecp = make_D(Fl, u0, v0, a, cc, t, pert)
                insens &= (Q0p == Q0 and ecp == ec)
            res.append((Q0, ec))
    print("   cases (branch x x14):", len(res), "; Q0 != 0 in all:", all(r[0] != 0 for r in res))
    print("   E coefficients X^0..X^2 all zero:", all(r[1][i] == 0 for r in res for i in range(3)))
    print("   E/q degree 1 (E at X^3) zero in all:", all(r[1][3] == 0 for r in res),
          "; E/q degree 2 (E at X^4) nonzero in all:", all(r[1][4] != 0 for r in res))
    print("   E through X^4 unchanged under random Q1, inner and x14 corrections:", insens)
    print("   distinct Q0:", sorted({str(r[0]) for r in res}))



# ---------- E: tuple (0,0,1), u = v = 11, inner labels 8, 1, Q = 14 ----------
def solve_E(Fl, t, kmax, pert=None, N=40, verbose=False):
    """Unknown series U = Z7/X = Z8/X, W12 = Z12/X, W15 = Z15/X, Q = q/X^2; Z9 = Z17 = 1, Z10 = 10 + X.
    x14 label t (Z14 = Z10 if t = 10, = 1 if t = 1, else t + pert X). Solve order by order through X^kmax:
    inner equations Psi(X W)/X^3, outer Psi(10 + X)/X^2; return series and E coefficients."""
    F = Fl.F
    xs = XS(Fl, N=N)
    X, c = xs.X, xs.c
    pz = pert or {}
    st = {"U": [F(11)], "W12": [F(8)], "W15": [F(1)], "Q": [F(14)]}
    names = ["U", "W12", "W15", "Q"]

    def ser(L, extra=None):
        return sum((c(x) * X**i for i, x in enumerate(L)), Fl.PR(0)) + (extra if extra is not None else Fl.PR(0))

    def setup(cur):
        U, W12, W15 = (ser(cur[n]) for n in names[:3])
        Q = ser(cur["Q"], pz.get("Q", Fl.PR(0)) * X ** (len(cur["Q"])))
        U = U + pz.get("U", Fl.PR(0)) * X ** len(cur["U"])
        q = Q * X**2
        Z = {7: U * X, 8: U * X, 9: c(1), 10: c(10) + X, 12: W12 * X, 15: W15 * X, 17: c(1)}
        if t == F(10):
            Z[14] = Z[10]
        elif t == F(1):
            Z[14] = c(1)
        else:
            Z[14] = c(t) + pz.get("t", Fl.PR(0)) * X
        Y = {k: xs.tr(q.mul_low(z_, xs.N)) for k, z_ in Z.items() if not z_.is_zero()}
        b = xs.bs(J3, Y)
        return q, Z, b

    def residuals(cur, k):
        q, Z, b = setup(cur)
        out = []
        for k_, off in ((7, 3), (12, 3), (15, 3), (10, 2)):
            ps, _ = (xs.Psi7 if k_ != 10 else xs.Psi)(b, q, Z[k_])
            co = ps.coeffs() + [F(0)] * (off + k + 2)
            assert all(co[i] == 0 for i in range(off + k)), f"residual below order at slot {k_}, k={k}"
            out.append(co[off + k])
        return out

    for k in range(0, kmax + 1):
        if k == 0:
            r = residuals(st, 0)
            assert r == [F(0)] * 4, f"Codex residues not a solution: {r}"
            if verbose:
                print("   degree 0 residues (11, 8, 1, 14) solve the reduced system")
            continue
        base = {n: st[n] + [F(0)] for n in names}
        r0 = residuals(base, k)
        Jm = []
        for n in names:
            e = {m: list(base[m]) for m in names}
            e[n][-1] = F(1)
            rn = residuals(e, k)
            Jm.append([rn[i] - r0[i] for i in range(4)])
        M = Fl.F  # tiny Gaussian elimination over the field
        A = [[Jm[j][i] for j in range(4)] + [-r0[i]] for i in range(4)]
        for col in range(4):
            piv = next((rw for rw in range(col, 4) if A[rw][col] != 0), None)
            assert piv is not None, f"singular Jacobian at degree {k}"
            A[col], A[piv] = A[piv], A[col]
            inv = A[col][col] ** -1
            A[col] = [x * inv for x in A[col]]
            for rw in range(4):
                if rw != col and A[rw][col] != 0:
                    f_ = A[rw][col]
                    A[rw] = [x - f_ * y for x, y in zip(A[rw], A[col])]
        sol = [A[i][4] for i in range(4)]
        for n, s_ in zip(names, sol):
            base[n][-1] = s_
        chk = residuals(base, k)
        assert chk == [F(0)] * 4, "residual not affine in the new coefficients"
        st = base
        if verbose:
            print(f"   degree {k}: U, W12, W15, Q coefficients", [str(x) for x in sol])
    q, Z, b = setup(st)
    E = xs.E(b)
    ec = E.coeffs() + [F(0)] * 12
    return st, ec[:12]


def partE():
    Fl = Field(10)
    F = Fl.F
    print("E. tuple (0,0,1), u = v = 11:")
    Hp = Fl.poly([1, 5] + [0] * 7 + [13])
    Rlab = [F(0)] + [r for r, e in Hp.roots()]
    ok14 = []
    for t in Rlab:
        st, ec = solve_E(Fl, t, 1)
        same = all(solve_E(Fl, t, 1, {n: Fl.PR(F(1))})[1][:5] == ec[:5] for n in ("Q", "U", "t"))
        assert all(ec[i] == 0 for i in range(4)), "E nonzero below X^4"
        ok14.append((str(t), ec[4] == 0, same))
    print("   x14 label -> E/q degree 2 vanishes, insensitive to degree-2 unknowns:", ok14)
    print("   labels allowed:", [l for l, z, s in ok14 if z], "(Codex: only 10)")
    st, ec = solve_E(Fl, F(10), 3, verbose=True)
    print("   ratios through degree one: U", [str(x) for x in st["U"][:2]], "W12", [str(x) for x in st["W12"][:2]],
          "W15", [str(x) for x in st["W15"][:2]], "(Codex: 11 + 11X, 8, 1 + 4X)")
    first = next((i for i, x in enumerate(ec) if x != 0), None)
    print(f"   E: first nonzero coefficient at X^{first}: {ec[first] if first is not None else None} (Codex: 5 at X^5)")
    same = all(solve_E(Fl, F(10), 3, {n: Fl.PR(F(1))})[1][: first + 1] == ec[: first + 1] for n in ("Q", "U"))
    print("   E through that order insensitive to degree-4 unknowns:", same)


if __name__ == "__main__":
    import sys

    parts = sys.argv[1:] or ["B6", "D", "E"]
    if "B6" in parts:
        partB6()
    if "D" in parts:
        partD()
    if "E" in parts:
        partE()
