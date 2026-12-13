"""Multiplicity 7 at the prime 17, unit centroid c = 1, sets J containing 17 and 18 (Claude, 2026-12-13).
Replaces stage (3)/(4) of s17m7.py, which (a) used ninth roots of unity for r = 8 rows and (b) evaluated mixed
near-zero/displacement forms without their relative scale.

Model. f = sum C(20,i) b_i x^i, b20 = 1, b19 = -1; J slots y = 1; f = x^17 (x - 1)^3 mod 17.
Row (I, r): slots of [7,16] reducing to 1 (I contains J n [7,16]); r = least index with b_r a unit at the indicator.
Near-zero witnesses: g = f/x^7 = 17 S(x) + x^10 T(x), S = sum_{i=7}^{16} A_i b_i x^(i-7), T = sum_{i>=17} C(20,i) b_i x^(i-17).
Low slots 7..r-1 are near zero; scaled a_r = 1, a_k = -sum_{k<i<=r} C(20-k,i-k) a_i x_k^(i-k) (x_k = y_k/q),
h = sum_{i<=r} A_i a_i z^(i-7), D = h(1), H = h - D z^10 (all near-zero roots of valuation t = 1/(17 - r)).
Pivot: r = 7 none (q any near-zero root); r >= 8: q = y7 (x7 = 1; y7 = 0 would give b7 = 0, multiplicity 8);
r = 9 pivot 8 is excluded since (A8 - 13 A7) a8 = 0 with A8 - 13 A7 = 14 mod 17 and a8 = -12.
Scales: q^(17-r)/17 = Bbar_r Dbar; a displacement delta at a unit witness has delta^2/17 = -bbar' (bbar' != 0), so
delta = sigma s q^((17-r)/2) with s^2 = -bbar'/(Bbar_r Dbar), sigma = +-1.
Weights (units 1/(2(17-r))): near-zero 2, displacement 17 - r. A monomial of weight w with e_o displacement factors
has value q^(w/2) * coeff * labels * sigmas * s^e_o.
Search: lowest nonconstant weight of E (exact zeros and simple-root identifications, 5-adic labels) must vanish.
Leaves: weight < 17 - r -> q-series lift with displacements 0 (valid below valuation 1/2), E tested through degree
ceil((17-r)/2) - 1; 17 - r <= weight < 2(17 - r) -> 'half' leaf, reported; weight >= 2(17 - r) or no nonconstant
term -> valuation-one test E(0)/17 + (weight-2(17-r) form) * Bbar_r Dbar."""

import json
import sys
from itertools import product
from math import comb

import flint
import sympy as sp

P, m = 17, 7
A = {i: comb(20, i) // P for i in range(m, 17)}
D_ = json.load(open("sieve7.json"))
LAB = [
    (c0, tuple(s))
    for c0, s in D_["labels"]
    if not (s[0] == 0 and s[1] == 0 and s[2] == 0)
]
z = sp.Symbol("z")
NODISP_BELOW_1 = False  # s27a.py r = 11: displacements first affect E and the lifts at valuation 1; search to weight 2n, lift to degree n - 1
FORCE_BP0 = False  # set by s26b.py: every displacement has valuation >= 1/2 (index 13, y18 = 1 + e)
SING = []  # (J, I, r, T, ctx, assignment) for every lift-singular leaf, used by s23dbl.py


def rows(J):
    req = [k for k in J if k <= 16]
    out = []
    for bits in product((0, 1), repeat=10):
        I = [k for k, bt in zip(range(m, 17), bits) if bt]
        if not all(k in I for k in req):
            continue
        Y = {k: (1 if k in I else 0) for k in range(m, 17)}
        b = {20: 1, 19: -1, 18: 1, 17: -1}
        for k in range(16, m - 1, -1):
            b[k] = -sum(
                comb(20 - k, i - k) * b[i] * Y[k] ** (i - k) for i in range(k + 1, 21)
            )
        f1 = sum(comb(20, i) * b[i] for i in range(m, 21))
        if f1 % 289 == 0:
            fp = sum(i * comb(20, i) * b[i] for i in range(m, 21))
            r = next(i for i in range(m, 17) if b[i] % 17)
            out.append((I, r, b[r] % 17, (fp // 17) % 17))
    return out


def Epoly(J, I, wt_of, wmax):
    V = [k for k in range(m, 17) if k not in J]
    pos = {k: n for n, k in enumerate(V)}
    wt = [wt_of(k) for k in V]
    W = lambda mm: sum(e * w for e, w in zip(mm, wt))
    z0 = (0,) * len(V)

    def mulvar(poly, k, e):
        out = {}
        n = pos[k]
        for mm, c in poly.items():
            if k in I:
                for j in range(e + 1):
                    m2 = list(mm)
                    m2[n] += j
                    m2 = tuple(m2)
                    if W(m2) <= wmax:
                        out[m2] = out.get(m2, 0) + c * comb(e, j)
            else:
                m2 = list(mm)
                m2[n] += e
                m2 = tuple(m2)
                if W(m2) <= wmax:
                    out[m2] = out.get(m2, 0) + c
        return out

    b = {20: {z0: 1}, 19: {z0: -1}, 18: {z0: 1}, 17: {z0: -1}}
    for k in range(16, m - 1, -1):
        acc = {}
        for i in range(k + 1, 21):
            term = b[i] if k in J else mulvar(b[i], k, i - k)
            for mm, c in term.items():
                acc[mm] = acc.get(mm, 0) - comb(20 - k, i - k) * c
        b[k] = {mm: c for mm, c in acc.items() if c}
    E = {z0: -57}
    for i in range(m, 17):
        for mm, c in b[i].items():
            E[mm] = E.get(mm, 0) + A[i] * c
    return V, wt, E


def low_h(r, xs):
    a = {r: sp.Integer(1)}
    for k in range(r - 1, m - 1, -1):
        a[k] = sp.expand(
            -sum(
                comb(20 - k, i - k) * a[i] * xs[k] ** (i - k)
                for i in range(k + 1, r + 1)
            )
        )
    h = sp.expand(sum(A[i] * a[i] * z ** (i - m) for i in range(m, r + 1)))
    return h, a


EXTRA_LOW = {}  # r -> list of configs, supplied by s27a.py for r = 10, 11 (point orbits of the low system)


def low_configs(r):
    if r in EXTRA_LOW:
        return EXTRA_LOW[r]
    """List of (sympy low dict, sympy H(z), D, description, defining polynomial of the parameter or None)."""
    u = sp.Symbol("u")
    if r == 7:
        h, _ = low_h(7, {})
        return [({}, sp.expand(h - h.subs(z, 1) * z**10), h.subs(z, 1), "r=7", None)]
    if r == 8:
        h, _ = low_h(8, {7: sp.Integer(1)})
        D = h.subs(z, 1)
        assert D % P
        return [({7: 1}, sp.expand(h - D * z**10), D, "r=8 pivot 7", None)]
    if r == 9:
        h, a = low_h(9, {7: sp.Integer(1), 8: u})
        D = sp.expand(h.subs(z, 1))
        H = sp.expand(h - D * z**10)
        out = []
        # D != 0: u = 0 or a root of H(u; u); D = 0: u a common root of D and u h(u; u)
        R17 = flint.fmpz_mod_poly_ctx(P)
        Uc = sp.Poly(sp.expand(u * H.subs(z, u)), u).all_coeffs()[::-1]
        for g, e in R17([int(c) % P for c in Uc]).factor()[1]:
            gc = [int(c) for c in g.coeffs()]
            Dg = R17([int(c) % P for c in sp.Poly(D, u).all_coeffs()[::-1]]).gcd(g)
            if Dg.degree() > 0:
                out.append(({7: 1, 8: "u"}, None, None, f"r=9 D=0 on factor {gc}", gc))
            out.append(({7: 1, 8: "u"}, H, D, f"r=9 pivot 7 u-factor {gc}", gc))
        return out
    raise ValueError(r)


class Ctx:
    """A field F_{17^N} with the low labels, H, its roots and s."""

    def __init__(self, low, H, D, gpoly, Brbar, bp):
        u = sp.Symbol("u")
        step = max(1, len(gpoly) - 1) if gpoly is not None else 1  # the field must contain the orbit's parameter
        N = step
        while True:
            F = flint.fq_default_ctx(P, N)
            PR = flint.fq_default_poly_ctx(F)
            ok = True
            uval = None
            if gpoly is not None:
                rts = PR([F(c) for c in gpoly]).roots()
                if not rts:
                    ok = False
                else:
                    uval = rts[0][0]
            if ok:
                sub = lambda e: self._ev(F, e, u, uval)
                Hp = PR([sub(sp.Poly(H, z).coeff_monomial(z**i)) for i in range(11)])
                hr = Hp.roots()
                if sum(e for _, e in hr) < Hp.degree():
                    ok = False
                else:
                    Dv = sub(D)
                    s2 = -F(bp) / (F(Brbar) * Dv) if bp else F(1)
                    if not s2.is_square():
                        ok = False
            if ok:
                break
            N += step
        self.F, self.PR, self.N = F, PR, N
        self.u = uval
        self.low = {k: (F(1) if v == 1 else uval if v == "u" else sub(v)) for k, v in low.items()}
        self.Hroots = hr
        self.mult = {x: e for x, e in hr}
        self.R = [F(0)] + [x for x, e in hr]
        self.simple = {x for x, e in hr if e == 1}
        self.H0 = Hp(F(0))
        self.Hp = Hp
        self.Dbar = Dv
        self.s = s2.sqrt()
        self.BD = F(Brbar) * Dv

    @staticmethod
    def _ev(F, e, u, uval):
        e = sp.expand(e)
        if u in e.free_symbols:
            p = sp.Poly(e, u)
            return sum((F(int(c) % P) * uval**k for (k,), c in p.terms()), F(0))
        return F(int(e) % P)


class Lift17:
    """q-series witnesses at 17 with displacements 0. pivot: slot with Z = 1 exactly (r >= 8) or None."""

    def __init__(self, J, I, r, ctx, T):
        self.J, self.I, self.r, self.ctx, self.T = set(J), set(I), r, ctx, T
        self.F, self.PR = ctx.F, ctx.PR
        self.q = self.PR.gen()
        self.prec = T + r + 4

    def c(self, n):
        return self.PR(self.F(n % P))

    def bs(self, Z):
        pr = self.prec
        b = {20: self.c(1), 19: self.c(-1)}
        for k in range(18, m - 1, -1):
            if k in self.J or k in self.I or k >= 17:
                yk = self.c(1)
            elif k in Z:
                yk = (self.q * Z[k]).truncate(pr)
            else:
                yk = None
            acc = self.PR(0)
            if yk is not None:
                yp = self.c(1)
                for i in range(k + 1, 21):
                    yp = yp.mul_low(yk, pr)
                    acc += (self.c(comb(20 - k, i - k)) * b[i]).mul_low(yp, pr)
            b[k] = (-acc).truncate(pr)
        return b

    def G(self, b, zs):
        pr, q = self.prec, self.q

        def S(x):
            acc, xp = self.PR(0), self.c(1)
            for i in range(m, 17):
                acc += (self.c(A[i]) * b[i]).mul_low(xp, pr)
                xp = xp.mul_low(x, pr)
            return acc.truncate(pr)

        def Tf(x):
            acc, xp = self.PR(0), self.c(1)
            for i in range(17, 21):
                acc += (self.c(comb(20, i)) * b[i]).mul_low(xp, pr)
                xp = xp.mul_low(x, pr)
            return acc.truncate(pr)

        Sq, Tq = S(q), Tf(q)
        y = (q * zs).truncate(pr)
        num = S(y) - Sq.mul_low(zs.pow_trunc(10, pr), pr).mul_low(Tf(y), pr).mul_low(
            Tq.inverse_series_trunc(pr), pr
        )
        co = num.truncate(pr).coeffs() + [self.F(0)] * pr
        sh = self.r - 7
        assert all(co[j] == 0 for j in range(sh)), "G not divisible"
        return co[sh : sh + self.T + 1]

    def E(self, b):
        e = (
            self.c(-57) + sum((self.c(A[i]) * b[i] for i in range(m, 17)), self.PR(0))
        ).truncate(self.prec)
        return (e.coeffs() + [self.F(0)] * (self.T + 2))[: self.T + 1]

    def run(self, labels, pivot):
        """labels: zc slot -> residue (all near-zero slots). Returns ('dead', j) / ('survives', T) / ('singular', ...)."""
        F = self.F
        Zc = {k: [x] + [F(0)] * self.T for k, x in labels.items() if x != 0}
        unk = [k for k in Zc if k != pivot]
        if pivot is not None:
            Zc[pivot] = [F(1)] + [F(0)] * self.T
        ser = lambda cs: sum(
            (self.PR(v) * self.q**i for i, v in enumerate(cs) if v != 0), self.PR(0)
        )

        def resid(Zc_):
            Z = {k: ser(v) for k, v in Zc_.items()}
            b = self.bs(Z)
            return {k: self.G(b, Z[k]) for k in unk}, self.E(b)

        g0, e0 = resid(Zc)
        assert all(g0[k][0] == 0 for k in unk), "labels not roots"
        if e0[0] != 0:
            return ("dead", 0)
        n = len(unk)
        if n:
            cols = []
            for k in unk:
                Z2 = {kk: v[:] for kk, v in Zc.items()}
                Z2[k][1] += F(1)
                g1, _ = resid(Z2)
                cols.append([g1[kk][1] - g0[kk][1] for kk in unk])
            M = [[cols[j][i] for j in range(n)] for i in range(n)]
            from lift3 import solve_lin

            if solve_lin(M, [F(0)] * n, F, n)[1]:
                return ("singular", 1)
        for j in range(1, self.T + 1):
            if n:
                g, _ = resid(Zc)
                x, _ = solve_lin(M, [-g[k][j] for k in unk], F, n)
                for c_, k in enumerate(unk):
                    Zc[k][j] += x[c_]
            g, e = resid(Zc)
            assert all(g[k][j] == 0 for k in unk)
            if e[j] != 0:
                return ("dead", j)
        return ("survives", self.T)


def labels_ok(zeros, classes, labs):
    return any(
        all(s[i - m] == 0 for i in zeros)
        and all(len({s[i - m] for i in c}) == 1 for c in classes)
        for c0, s in labs
    )


def run_set(name, J, verbose=True, labJ=None):
    assert 17 in J and 18 in J
    labJ = J if labJ is None else labJ  # slots whose 5-adic label must equal the centroid's
    labs = [(c0, s) for c0, s in LAB if all(s[i - m] == c0 for i in labJ)]
    summary = []
    for I, r, Brbar, bp in rows(J):
        tag = f"{name} row {''.join('1' if k in I else '0' for k in range(m, 17))} r {r} bbar' {bp}"
        bp0 = bp == 0 or FORCE_BP0  # bbar' = 0: displacements have valuation > 1/2; search near-zero forms below weight 17 - r only
        if (r not in (7, 8, 9) and r not in EXTRA_LOW) or r != min(I):
            print(tag, "NOT HANDLED HERE (bbar' = 0 or r not in 7..9)", flush=True)
            summary.append((tag, "not handled"))
            continue
        n = 17 - r
        wmax = 2 * n
        V, wt, E = Epoly(J, I, lambda k: (99 if bp0 else n) if k in I else 2, wmax)
        E0 = E[(0,) * len(V)]
        assert E0 % 17 == 0
        zc = [k for k in V if k not in I]
        oc = [k for k in V if k in I]
        T = n - 1 if NODISP_BELOW_1 else -(-n // 2) - 1  # E tested through degree ceil(n/2) - 1 (n - 1 if no displacement below valuation 1)
        for low, H, Dv, desc, gpoly in low_configs(r):
            if H is None:
                print(tag, desc, "D = 0 CONFIG: NOT HANDLED", flush=True)
                summary.append((tag, desc, "D=0"))
                continue
            assert all(k in zc for k in low)
            ctx = Ctx(low, H, Dv, gpoly, Brbar, bp)
            F = ctx.F
            if ctx.H0 == 0:
                print(tag, desc, "H(0) = 0: NOT HANDLED", flush=True)
                summary.append((tag, desc, "H(0)=0"))
                continue
            stats = {
                "nodes": 0,
                "lift_dead": 0,
                "lift_surv": [],
                "lift_sing": [],
                "half": [],
                "v1_dead": 0,
                "v1_surv": [],
            }

            def stage_v1(assign, Pw):
                tot = F((E0 // 17) % 17)
                for mm, c in Pw.items():
                    t = F(c) * ctx.BD
                    for j, e in enumerate(mm):
                        if e:
                            t *= assign[V[j]] ** e
                            if V[j] in oc:
                                t *= ctx.s**e
                    tot += t
                return tot == 0

            def lift_leaf(assign):
                rest = [k for k in zc if k not in assign]
                for vals in product(ctx.R, repeat=len(rest)):
                    a = dict(assign)
                    a.update(zip(rest, vals))
                    if not ok_labels(a):
                        continue
                    labels = {k: a[k] for k in zc}
                    if any(x != 0 and ctx.mult.get(x, 1) > 1 for x in labels.values()):
                        stats["lift_sing"].append({k: str(v) for k, v in a.items()})
                        SING.append((J, I, r, T, ctx, dict(a)))
                        continue
                    st = Lift17(J, I, r, ctx, T).run(labels, 7 if r >= 8 else None)
                    if st[0] == "dead":
                        stats["lift_dead"] += 1
                    elif st[0] == "singular":
                        stats["lift_sing"].append({k: str(v) for k, v in a.items()})
                        SING.append((J, I, r, T, ctx, dict(a)))
                    else:
                        stats["lift_surv"].append({k: str(v) for k, v in a.items()})

            def ok_labels(assign):
                zeros = {k for k in zc if k in assign and assign[k] == 0}
                classes = {}
                for k, x in assign.items():
                    if k in zc and x != 0 and x in ctx.simple:
                        classes.setdefault(("z", x), []).append(k)
                    if k in oc:
                        classes.setdefault(("o", x), []).append(k)
                return labels_ok(
                    zeros, [c for c in classes.values() if len(c) > 1], labs
                )

            def node(assign):
                stats["nodes"] += 1
                if not ok_labels(assign):
                    return
                zl = {k for k in zc if k in assign and assign[k] == 0}
                cls = {}
                for k, x in assign.items():
                    if k in zc and x != 0 and x in ctx.simple:
                        cls.setdefault(("z", x), []).append(k)
                    if k in oc:
                        cls.setdefault(("o", x), []).append(k)
                rep = {i: c[0] for c in cls.values() for i in c}
                E2 = {}
                for mm, c in E.items():
                    if any(mm[j] and V[j] in zl for j in range(len(V))):
                        continue
                    m2 = [0] * len(V)
                    for j, e in enumerate(mm):
                        if e:
                            m2[V.index(rep.get(V[j], V[j]))] += e
                    m2 = tuple(m2)
                    E2[m2] = (E2.get(m2, 0) + c) % 17
                E2 = {mm: c for mm, c in E2.items() if c and sum(mm)}
                W = lambda mm: sum(e * x for e, x in zip(mm, wt))
                if NODISP_BELOW_1 and (not E2 or min(W(mm) for mm in E2) >= 2 * n):
                    stats["half"].append(("nodisp >= 2n", {k: str(v) for k, v in assign.items()}))
                    return
                if bp0 and not NODISP_BELOW_1 and (not E2 or min(W(mm) for mm in E2) >= n):
                    stats["half"].append(("bp0 >= n", {k: str(v) for k, v in assign.items()}))
                    return
                if not E2 or min(W(mm) for mm in E2) > wmax:
                    if stage_v1(assign, {}):
                        stats["v1_surv"].append({k: str(v) for k, v in assign.items()})
                    else:
                        stats["v1_dead"] += 1
                    return
                w = min(W(mm) for mm in E2)
                Pw = {mm: c for mm, c in E2.items() if W(mm) == w}
                args = sorted({V[j] for mm in Pw for j in range(len(V)) if mm[j]})
                new = [k for k in args if k not in assign]
                if w == wmax and not new:
                    if stage_v1(assign, Pw):
                        stats["v1_surv"].append({k: str(v) for k, v in assign.items()})
                    else:
                        stats["v1_dead"] += 1
                    return

                def ev(a):
                    tot = F(0)
                    for mm, c in Pw.items():
                        t = F(c)
                        for j, e in enumerate(mm):
                            if e:
                                t *= a[V[j]] ** e
                                if V[j] in oc:
                                    t *= ctx.s**e
                        tot += t
                    return tot

                doms = [ctx.R if k in zc else [F(1), F(-1)] for k in new]
                for vals in product(*doms):
                    a = dict(assign)
                    a.update(zip(new, vals))
                    if w == wmax:
                        if not ok_labels(a):
                            continue
                        if stage_v1(a, Pw):
                            stats["v1_surv"].append({k: str(v) for k, v in a.items()})
                        else:
                            stats["v1_dead"] += 1
                        continue
                    if ev(a) != 0:
                        continue
                    if new:
                        node(a)
                        continue
                    if w < n or (NODISP_BELOW_1 and w < 2 * n):
                        lift_leaf(a)
                    else:
                        stats["half"].append((w, {k: str(v) for k, v in a.items()}))

            node({k: v for k, v in ctx.low.items()})
            res = (
                len(stats["lift_surv"]),
                len(stats["lift_sing"]),
                len(stats["half"]),
                len(stats["v1_surv"]),
            )
            print(
                tag,
                desc,
                f"F_17^{ctx.N}",
                "nodes",
                stats["nodes"],
                "lift dead",
                stats["lift_dead"],
                "lift surv",
                res[0],
                "lift singular",
                res[1],
                "half leaves",
                res[2],
                "v1 dead",
                stats["v1_dead"],
                "v1 surv",
                res[3],
                flush=True,
            )
            for key in ("lift_surv", "lift_sing", "half", "v1_surv"):
                for x in stats[key][:3]:
                    print("     ", key, x, flush=True)
            summary.append((tag, desc, res))
    return summary


if __name__ == "__main__":
    sets = json.loads(sys.argv[1])
    for name, J in sets.items():
        run_set(name, tuple(J))
