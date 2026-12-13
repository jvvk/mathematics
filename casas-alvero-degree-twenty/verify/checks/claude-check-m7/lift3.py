"""Singular-Jacobian branches of lift7 / check16 (Claude, 2026-12-13). Independent of Codex's code.

Series in S with q = S^2 (y = qZ), over the residue field F. A witness slot k has a kind:
  'fix'  Z = 1 exactly (the pivot y7 = q, or a witness equal to it);
  'gen'  Z_k = x_k + sum c_{k,s} S^s, a root of G (lift7.Eng.G with 19 eliminated through the root q);
  'div'  residue 1 with 1 a double root of H: the root of G1 = G/(Z - 1) near 1 (G(1) = 0 identically).
Solve (generic Hensel with a singular order-0 Jacobian J0):
  order 1: R_1 = J0 c_1, so c_1 = K theta (K a kernel basis);
  order 2: Lambda R_2(c_1 = K theta, c_2 = 0) = 0 (Lambda a left-kernel basis): a quadratic system in theta, solved over F;
  order t >= 3: R_t is affine in (c_t, and the kernel part phi of c_{t-1}); solve J0 c_t + M phi = -R_t, and require
  phi to be unique (else 'degenerate', undecided).
With k = dim ker J0 = 0 this is plain Newton. Every solution is checked: all residuals vanish through the tested order.
E = f(1)/19 is tested through S-order L (E's S^j coefficient uses Z coefficients up to j - 2).
A branch is undecided (reported, never silently dropped) when: k > 2, the quadratic system is identically zero or has a
root outside F, or phi is not unique."""

from itertools import product
from math import comb

from lift7 import A, Eng, labels_ok, m

ONE = None


def rref(M, F):
    """Row-reduce a copy of M; returns (R, pivots)."""
    R = [row[:] for row in M]
    piv = []
    rows, cols = len(R), (len(R[0]) if R else 0)
    r = 0
    for c in range(cols):
        p = next((i for i in range(r, rows) if R[i][c] != 0), None)
        if p is None:
            continue
        R[r], R[p] = R[p], R[r]
        iv = R[r][c] ** -1
        R[r] = [v * iv for v in R[r]]
        for i in range(rows):
            if i != r and R[i][c] != 0:
                f = R[i][c]
                R[i] = [a - f * b for a, b in zip(R[i], R[r])]
        piv.append(c)
        r += 1
        if r == rows:
            break
    return R, piv


def kernel(M, F, ncols):
    if not M:
        return [[F(1) if i == j else F(0) for i in range(ncols)] for j in range(ncols)]
    R, piv = rref(M, F)
    free = [c for c in range(ncols) if c not in piv]
    out = []
    for f in free:
        v = [F(0)] * ncols
        v[f] = F(1)
        for i, c in enumerate(piv):
            v[c] = -R[i][f]
        out.append(v)
    return out


def solve_lin(M, rhs, F, ncols):
    """One solution of M x = rhs (free variables 0) or None; also returns the kernel."""
    aug = [row[:] + [b] for row, b in zip(M, rhs)]
    R, piv = rref(aug, F)
    if ncols in piv:
        return None, None
    x = [F(0)] * ncols
    for i, c in enumerate(piv):
        x[c] = R[i][ncols]
    return x, kernel(M, F, ncols)


class Eng3(Eng):
    def __init__(self, J, r, Fl, roots):
        super().__init__(J, r, Fl, roots)
        self.S = self.R.gen()

    def ser(self, cs, prec):
        return sum(
            (self.R(c) * self.S**i for i, c in enumerate(cs[:prec]) if c != 0),
            self.R(0),
        )

    def bsS(self, Z, prec):
        R = self.R
        b = {20: self.c(1), 19: self.c(-1)}
        S2 = (self.S**2).truncate(prec)
        for k in range(18, m - 1, -1):
            if k in self.J:
                acc = sum(
                    (self.c(comb(20 - k, i - k)) * b[i] for i in range(k + 1, 21)), R(0)
                )
            elif k in Z:
                y = S2.mul_low(Z[k], prec)
                yp = self.c(1)
                acc = R(0)
                for i in range(k + 1, 21):
                    yp = yp.mul_low(y, prec)
                    acc += (self.c(comb(20 - k, i - k)) * b[i]).mul_low(yp, prec)
            else:
                acc = R(0)
            b[k] = (-acc).truncate(prec)
        return b

    def GS(self, b, z, prec, divided):
        """G (or G1) at S-series z: coefficient list in S, orders 0 .. prec - 2r - 1."""
        R = self.R
        q = (self.S**2).truncate(prec)
        inv = (self.c(20) - q).inverse_series_trunc(prec)
        zp = [self.c(1)]
        for _ in range(19):
            zp.append(zp[-1].mul_low(z, prec))
        qp = self.c(1)
        acc = R(0)
        for i in range(19):
            if i >= m:
                if divided:
                    term = -sum(zp[i:19], R(0)) + zp[19].mul_low(q, prec).mul_low(
                        inv, prec
                    )
                else:
                    fr = (self.c(20) - q.mul_low(z, prec)).mul_low(inv, prec)
                    term = zp[i] - zp[19].mul_low(fr, prec)
                acc += (self.c(A[i]) * b[i]).mul_low(qp, prec).mul_low(term, prec)
            qp = qp.mul_low(q, prec)
        co = acc.truncate(prec).coeffs() + [self.F(0)] * prec
        sh = 2 * self.r
        assert all(co[j] == 0 for j in range(sh)), "numerator not divisible by q^r"
        return co[sh:prec]

    def ES(self, Z, n):
        """E coefficients in S, orders 0..n."""
        prec = n + 1
        b = self.bsS(Z, prec)
        e = (
            self.c(-1) + sum((self.c(A[i]) * b[i] for i in range(m, 19)), self.R(0))
        ).truncate(prec)
        return (e.coeffs() + [self.F(0)] * prec)[:prec]


def solve_quadratics(polys, kd, eng):
    """Common roots in F^kd of kd quadratics (dicts monomial -> coefficient). Returns (list, reason or None).
    kd = 2: Sylvester resultant in t of two formal quadratics, then gcds. kd = 3: only the decoupled case, where a
    change of equations makes equation i involve theta_i alone; otherwise undecided."""
    F = eng.F
    PR = eng.Fl.PR
    X = PR.gen()

    def uni(p, i, fixed):
        """p as a polynomial in theta_i with the other coordinates fixed (dict index -> value)."""
        out = PR(0)
        for mo, c in p.items():
            v = c
            for t, e in enumerate(mo):
                if t != i:
                    v *= fixed[t] ** e
            out += PR(v) * X ** mo[i]
        return out

    if kd == 2:
        def tco(p, j):
            return sum((PR(c) * X ** mo[0] for mo, c in p.items() if mo[1] == j), PR(0))

        p = [tco(polys[0], j) for j in range(3)]
        q = [tco(polys[1], j) for j in range(3)]
        res2 = (p[2] * q[0] - p[0] * q[2]) ** 2 - (p[2] * q[1] - p[1] * q[2]) * (p[1] * q[0] - p[0] * q[1])
        if res2 == 0:
            return [], "kd2 resultant identically zero"
        srts = res2.roots()
        if sum(e for _, e in srts) < res2.degree():
            return [], "kd2 resultant root outside F"
        out = []
        for s0, _ in srts:
            P1, P2 = uni(polys[0], 1, {0: s0}), uni(polys[1], 1, {0: s0})
            if P1 == 0 and P2 == 0:
                return [], "kd2 fibre identically zero"
            g = P1.gcd(P2) if P1 != 0 and P2 != 0 else (P1 if P2 == 0 else P2)
            if g.degree() == 0:
                continue
            trts = g.roots()
            if sum(e for _, e in trts) < g.degree():
                return [], "kd2 t root outside F"
            out += [[s0, t0] for t0, _ in trts]
        return out, None
    # kd == 3: decoupled case. Row-reduce the coefficient matrix over the non-pure monomials (cross terms and the
    # constant are allowed only as described): need equations e_i in theta_i alone.
    mons = sorted({mo for p in polys for mo in p})
    cross = [mo for mo in mons if sum(1 for e in mo if e) >= 2]
    if any(p.get(mo, F(0)) != 0 for p in polys for mo in cross):
        # try to eliminate cross terms by row operations
        M = [[p.get(mo, F(0)) for mo in cross] for p in polys]
        if kernel([list(r) for r in zip(*M)], F, len(polys)):
            pass
        return [], "kd3 with cross terms"
    # pure: each polynomial is a sum of univariate pieces; row-reduce on the quadratic and linear pure monomials
    pure = {i: [mo for mo in mons if mo[i] and sum(mo) == mo[i]] for i in range(kd)}
    order = [mo for i in range(kd) for mo in sorted(pure[i], key=lambda m: -sum(m))]
    M = [[p.get(mo, F(0)) for mo in order] + [p.get(tuple([0] * kd), F(0))] for p in polys]
    R, piv = rref(M, F)
    eqs = {}
    for row in R:
        nz = {order[c] for c in range(len(order)) if row[c] != 0}
        idx = {next(t for t, e in enumerate(mo) if e) for mo in nz}
        if len(idx) > 1:
            return [], "kd3 not decoupled"
        if not idx:
            if row[-1] != 0:
                return [], None
            continue
        i = idx.pop()
        poly = PR(row[-1]) + sum((PR(row[c]) * X ** sum(order[c]) for c in range(len(order))), PR(0))
        eqs.setdefault(i, []).append(poly)
    if set(eqs) != set(range(kd)):
        return [], "kd3 underdetermined"
    choices = []
    for i in range(kd):
        g = eqs[i][0]
        for h in eqs[i][1:]:
            g = g.gcd(h)
        rts = g.roots()
        if sum(e for _, e in rts) < g.degree():
            return [], "kd3 root outside F"
        choices.append([x for x, _ in rts])
    from itertools import product as pr
    return [list(c) for c in pr(*choices)], None


def solve3(eng, kinds, res, T, tie=None):
    """tie: slot -> representative slot (witnesses forced equal); default none."""
    tie = tie or {}
    """Solutions with residuals vanishing through S-order T - 1; coefficient lists of length T.
    Returns (list of Z dicts, list of undecided reasons)."""
    F = eng.F
    W = [k for k in kinds if kinds[k] != "fix" and tie.get(k, k) == k]
    n = len(W)
    coef = {k: [res[k]] + [F(0)] * (T - 1) for k in kinds if tie.get(k, k) == k}
    for k in coef:
        if kinds[k] == "fix":
            coef[k] = [F(1)] + [F(0)] * (T - 1)
    prec = T + 2 * eng.r + 2

    def R_at(cf, t):
        Z = {k: eng.ser(cf[tie.get(k, k)], T) for k in kinds}
        b = eng.bsS(Z, prec)
        return [eng.GS(b, Z[k], prec, kinds[k] == "div")[t] for k in W]

    r0 = R_at(coef, 0)
    if any(v != 0 for v in r0):
        return [], ["residue not a root"]
    if T <= 1 or n == 0:
        return [{k: eng.ser(coef[tie.get(k, k)], T) for k in kinds}], []

    def col(cf, t, k, s, base):
        c2 = {kk: v[:] for kk, v in cf.items()}
        c2[k][s] += F(1)
        return [a - b for a, b in zip(R_at(c2, t), base)]

    base1 = R_at(coef, 1)
    assert all(v == 0 for v in base1), "order-1 residual with c_1 = 0"
    cols = [col(coef, 1, k, 1, base1) for k in W]
    J0 = [[cols[j][i] for j in range(n)] for i in range(n)]
    K = kernel(J0, F, n)
    kd = len(K)
    Lam = kernel([list(r) for r in zip(*J0)], F, n)
    branches = []
    if kd == 0:
        branches = [coef]
    else:
        if T <= 2:
            return [{k: eng.ser(coef[tie.get(k, k)], T) for k in kinds}], ["T <= 2 with singular J0"]
        if kd > 3:
            return [], [f"kernel dim {kd}"]

        def proj(theta):
            cf = {kk: v[:] for kk, v in coef.items()}
            for j, k in enumerate(W):
                cf[k][1] = sum((th * K[i][j] for i, th in enumerate(theta)), F(0))
            r2 = R_at(cf, 2)
            return [sum((l[j] * r2[j] for j in range(n)), F(0)) for l in Lam], cf

        # interpolate the quadratic map theta -> Lambda R_2 (degree <= 2 in each coordinate)
        if kd == 1:
            pts = [F(0), F(1), F(-1)]
            vals = [proj([p])[0] for p in pts]
            outs = []
            for row in range(len(Lam)):
                v0, v1, vm = vals[0][row], vals[1][row], vals[2][row]
                a2 = (v1 + vm) * F(2) ** -1 - v0
                a1 = (v1 - vm) * F(2) ** -1
                outs.append((a2, a1, v0))
            # common roots of the len(Lam) = 1 quadratic
            a2, a1, a0 = outs[0]
            v3 = proj([F(3)])[0][0]
            assert a2 * 9 + a1 * 3 + a0 == v3, "not quadratic"
            if a2 == 0 and a1 == 0:
                return [], (["quadratic identically zero"] if a0 == 0 else [])
            poly = eng.Fl.poly([a0, a1, a2])
            rts = poly.roots()
            deg = poly.degree()
            if sum(e for _, e in rts) < deg:
                why = f"quadratic root outside F (disc {a1 * a1 - 4 * a2 * a0})"
                return [], [why]
            thetas = [[x] for x, e in rts]
        else:
            # kd >= 2: interpolate each quadratic exactly (monomials of degree <= 2, checked on extra points)
            mons = [tuple(1 if t == i else 0 for t in range(kd)) for i in range(kd)]
            mons = [tuple([0] * kd)] + mons + [tuple(a + b for a, b in zip(mons[i], mons[j2]))
                                                for i in range(kd) for j2 in range(i, kd)]
            import random as _r
            rg = _r.Random(len(mons))
            rnd = [[F(rg.randrange(19)) for _ in range(kd)] for _ in range(len(mons) + 8)]

            def mv(pt, mo):
                out = F(1)
                for a, e in zip(pt, mo):
                    out *= a ** e
                return out

            vals = [proj(pt)[0] for pt in rnd]
            Mi = [[mv(pt, mo) for mo in mons] for pt in rnd]
            polys = []
            for row in range(len(Lam)):
                x, ker = solve_lin(Mi, [v[row] for v in vals], F, len(mons))
                assert x is not None and not ker, "not quadratic / interpolation not unique"
                polys.append(dict(zip(mons, x)))
            thetas, why = solve_quadratics(polys, kd, eng)
            if why:
                return [], [why]
        for th in thetas:
            _, cf = proj(th)
            r2 = R_at(cf, 2)
            # c_2 particular: J0 c_2 = -r2
            x, _ = solve_lin(J0, [-v for v in r2], F, n)
            if x is None:
                return [], ["order 2 inconsistent after theta (bug)"]
            for j, k in enumerate(W):
                cf[k][2] = x[j]
            branches.append(cf)
    sols, und = [], []
    for cf in branches:
        start = 1 if kd == 0 else 3
        ok = True
        for t in range(start, T):
            base = R_at(cf, t)
            cols = [col(cf, t, k, t, base) for k in W]
            if kd:
                for v in K:
                    c2 = {kk: vv[:] for kk, vv in cf.items()}
                    for j, k in enumerate(W):
                        c2[k][t - 1] += v[j]
                    cols.append([a - b for a, b in zip(R_at(c2, t), base)])
            nc = len(cols)
            M = [[cols[j][i] for j in range(nc)] for i in range(n)]
            x, ker = solve_lin(M, [-v for v in base], F, nc)
            if x is None:
                ok = False
                break
            if kd and any(any(v[n + i] != 0 for i in range(kd)) for v in ker):
                und.append(f"phi not unique at order {t}")
                ok = False
                break
            for j, k in enumerate(W):
                cf[k][t] += x[j]
                if kd:
                    cf[k][t - 1] += sum((x[n + i] * K[i][j] for i in range(kd)), F(0))
        if not ok:
            continue
        # verify (affinity assumptions included): all residuals vanish through order T - 1, except the last
        # kernel component, which only matters at order T
        Z = {k: eng.ser(cf[tie.get(k, k)], T) for k in kinds}
        b = eng.bsS(Z, prec)
        for k in W:
            g = eng.GS(b, Z[k], prec, kinds[k] == "div")
            assert all(v == 0 for v in g[:T]), ("residual", k, [str(v) for v in g[:T]])
        sols.append(Z)
    return sols, und


def ties(res, kinds):
    """All ways the 'gen' witnesses at each double residue take at most two values (the two roots of G near it):
    for each such residue, the first slot is class A, every other slot joins A or a class B led by its first member."""
    from itertools import product as pr
    groups = {}
    for k in sorted(res):
        if kinds[k] == "gen" and ENG_MULT.get(res[k], 1) == 2:
            groups.setdefault(res[k], []).append(k)
    per = []
    for x, ks in groups.items():
        opts = []
        for bits in pr((0, 1), repeat=len(ks) - 1):
            cls = [0] + list(bits)
            reps = {}
            t = {}
            for k, c in zip(ks, cls):
                reps.setdefault(c, k)
                t[k] = reps[c]
            opts.append(t)
        per.append(opts)
    for choice in pr(*per):
        t = {}
        for d in choice:
            t.update(d)
        yield t


ENG_MULT = {}


def run_branch(eng, assign, L0, fixed, one_double, accept=None):
    """DFS over S-levels L0 .. 2N - 1 from a branch assignment. fixed: slots with Z = 1 exactly.
    one_double: 1 is a double root of H (residue-1 slots: 'fix' or 'div')."""
    F = eng.F
    one = F(1)
    ENG_MULT.clear()
    ENG_MULT.update(eng.mult)
    assert all(e <= 2 for e in eng.mult.values()), "root of H of multiplicity > 2"
    st = {"dead": 0, "survivors": [], "undecided": [], "solves": 0}

    def ok(a):
        zeros = {k for k, x in a.items() if x == 0}
        cls = {}
        for k, x in a.items():
            if x != 0 and eng.mult.get(x, 1) == 1:
                cls.setdefault(x, []).append(k)
        return labels_ok(zeros, [c for c in cls.values() if len(c) > 1], eng.labs)

    def rec(a, L):
        if L >= 2 * eng.N:
            st["survivors"].append({k: str(v) for k, v in a.items()})
            return
        new = [k for k in eng.off if k not in a and 2 * eng.gap[k] <= L]
        for vals in product(eng.dom, repeat=len(new)):
            a2 = dict(a)
            a2.update(zip(new, vals))
            if new and not ok(a2):
                continue
            if accept is not None and not accept(a2):
                continue
            res = {k: x for k, x in a2.items() if x != 0}
            opts = []
            for k, x in res.items():
                if k in fixed:
                    opts.append(["fix"])
                elif x == one and one_double:
                    opts.append(["fix", "div"])
                else:
                    opts.append(["gen"])
            for combo, tie in ((c, t) for c in product(*opts) for t in ties(res, dict(zip(res, c)))):
                kinds = dict(zip(res, combo))
                st["solves"] += 1
                T = max(L - 1, 1)
                sols, und = solve3(eng, kinds, res, T, tie)
                for w in und:
                    if w != "residue not a root":
                        st["undecided"].append(
                            ({k: str(v) for k, v in a2.items()}, combo, L, w)
                        )
                for Z in sols:
                    e = eng.ES(Z, L)
                    if any(v != 0 for v in e):
                        st["dead"] += 1
                        continue
                    rec(a2, L + 1)

    rec(dict(assign), L0)
    return st


def extend(eng, factor=2):
    """The same engine over F_{p^(factor k)}, with an explicit embedding of F (generator -> a root of F's modulus)."""
    from engine import Field

    F = eng.F
    k = F.degree()
    Fl2 = Field(factor * k)
    F2 = Fl2.F
    modc = [int(c) for c in F.modulus().coeffs()]
    rho = Fl2.poly(modc).roots()[0][0]

    def emb(x):
        cs = [int(c) for c in x.to_list()] if hasattr(x, "to_list") else [int(c) for c in x.polynomial().coeffs()]
        return sum((F2(c) * rho ** i for i, c in enumerate(cs)), F2(0))

    roots2 = [(emb(x), e) for x, e in eng.roots]
    eng2 = Eng3(sorted(eng.J), eng.r, Fl2, roots2)
    # sanity: the embedded roots are exactly the roots of H over F2 (H splits over F already)
    return eng2, emb
