"""Check 15, lifting stage (Claude, 2026-12-13). Independent of Codex's code.

For each 'higher' leaf of dfs7.py (lowest form of E = f(1)/19 vanished with every argument assigned), lift the scaled
witnesses Z_k = y_k / q as power series in q over the residue field and test E coefficient by coefficient through
degree 18 - r (the coefficients below 19 - r are exactly the mod-19 reductions, since 19 = unit * q^(19-r)).
Unassigned free slots are enumerated at the degree equal to their gap (next member of J u {19} minus the slot), because
y_k = q Z_k first changes E in that degree. Labels: 0 = exact zero (H(0) != 0), else a root of the scaled polynomial H.
Simple roots are lifted by Newton with the order-0 Jacobian J0 (exact: the order-j residual is affine in the order-j
coefficients with matrix J0). A singular J0 (double root of H) is recorded, not decided here.

Model: f = sum C(20,i) b_i x^i, b20 = 1, b19 = -1 (centroid 1), b_k = -sum_{i>k} C(20-k,i-k) b_i y_k^(i-k).
Root equation of y = qZ with 19 eliminated through the root q (Z = 1):
  G(Z) = [sum_{i=m}^{18} A_i b_i (qZ)^i - Z^19 (20 - qZ)/(20 - q) * sum_{i=m}^{18} A_i b_i q^i] / q^r.
Progress: lift7_progress.jsonl (one line per leaf, resumable). Status: python3 lift7.py status
"""

import json
import os
import sys
from itertools import product
from math import comb, lcm

import flint
from engine import Field, P

m = 7
A = {i: (comb(20, i) // P) % P for i in range(m, 19)}
PROG = "lift7_progress.jsonl"
D = json.load(open("sieve7.json"))
LAB = [(c0, tuple(s)) for c0, s in D["labels"]]
LEAVES = json.load(open("dfs7_higher.json"))


def field_for(Hc, u_poly=None):
    """Same construction as dfs7.py: smallest F19^N containing u and all roots of H(z;u)."""
    N = 1 if u_poly is None else len(u_poly) - 1
    while True:
        Fl = Field(N)
        u = None if u_poly is None else Fl.roots(u_poly)[0][0]
        fac = Fl.poly(Hc(u)).factor()[1]
        need = lcm(*[g.degree() for g, e in fac])
        if need == 1:
            return Fl, u, Fl.poly(Hc(u)).roots()
        N *= need


def groups():
    G = {
        7: [field_for(lambda u: [1] + [0] * 11 + [-1])],
        8: [field_for(lambda u: [8, -1] + [0] * 10 + [-7])],
        9: [],
    }
    R19 = flint.fmpz_mod_poly_ctx(19)
    for g, e in R19([0, -9, -1, -2] + [0] * 9 + [4, 8]).factor()[1]:
        G[9].append(
            field_for(
                lambda u: [-u - 9, -7 * u, 5] + [0] * 9 + [8 * u + 4],
                [int(c) for c in g.coeffs()],
            )
        )
    return G


def labels_ok(zeros, classes, labs):
    for c0, s in labs:
        if any(s[i - m] != 0 for i in zeros):
            continue
        if any(len({s[i - m] for i in cl}) > 1 for cl in classes):
            continue
        return True
    return False


def inverse(M, F):
    """Gauss-Jordan inverse over F, None if singular."""
    n = len(M); A2 = [list(M[i]) + [F(1) if i == j else F(0) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if A2[r][c] != 0), None)
        if p is None: return None
        A2[c], A2[p] = A2[p], A2[c]; iv = A2[c][c] ** -1; A2[c] = [v * iv for v in A2[c]]
        for r in range(n):
            if r != c and A2[r][c] != 0:
                f = A2[r][c]; A2[r] = [v - f * w for v, w in zip(A2[r], A2[c])]
    return [row[n:] for row in A2]


class Eng:
    def __init__(self, J, r, Fl, roots):
        self.J, self.r, self.Fl = set(J), r, Fl
        self.F = Fl.F
        self.R = Fl.PR
        self.q = self.R.gen()
        self.N = 19 - r
        self.roots = roots
        self.mult = {x: e for x, e in roots}
        self.dom = [self.F(0)] + [x for x, e in roots]
        self.off = [k for k in range(m, 19) if k not in self.J]
        nxt = lambda k: min(j for j in list(self.J) + [19] if j > k)
        self.gap = {k: nxt(k) - k for k in self.off}
        self.labs = [(c0, s) for c0, s in LAB if all(s[i - m] == c0 for i in self.J)]

    def c(self, n):
        return self.R(self.F(n % P))

    def bs(self, Y, prec):
        """b_i as series mod q^prec; Y: k -> series y_k off J (absent = exact 0)."""
        R = self.R
        b = {20: self.c(1), 19: self.c(-1)}
        for k in range(18, m - 1, -1):
            if k in self.J:
                acc = sum(
                    (self.c(comb(20 - k, i - k)) * b[i] for i in range(k + 1, 21)), R(0)
                )
            elif k in Y:
                y = Y[k]
                yp = self.c(1)
                acc = R(0)
                for i in range(k + 1, 21):
                    yp = yp.mul_low(y, prec)
                    acc += (self.c(comb(20 - k, i - k)) * b[i]).mul_low(yp, prec)
            else:
                acc = R(0)
            b[k] = (-acc).truncate(prec)
        return b

    def Ys(self, Z, prec):
        return {k: (self.q * z).truncate(prec) for k, z in Z.items()}

    def G(self, b, z, prec):
        """root equation at scaled point z (series), result mod q^(prec - r)."""
        R, q = self.R, self.q
        S0 = R(0)
        S1 = R(0)
        yz = (q * z).truncate(prec)
        qp = self.c(1)
        yp = self.c(1)
        for i in range(19):
            if i >= m:
                S0 += (self.c(A[i]) * b[i]).mul_low(qp, prec)
                S1 += (self.c(A[i]) * b[i]).mul_low(yp, prec)
            qp = qp.mul_low(q, prec)
            yp = yp.mul_low(yz, prec)
        fr = (self.c(20) - yz).mul_low(
            (self.c(20) - q).inverse_series_trunc(prec), prec
        )
        z19 = z.pow_trunc(19, prec)
        num = (S1 - z19.mul_low(fr, prec).mul_low(S0, prec)).truncate(prec)
        co = num.coeffs() + [self.F(0)] * prec
        assert all(co[j] == 0 for j in range(self.r)), "numerator not divisible by q^r"
        return co[self.r : prec]

    def E(self, b, prec):
        e = (
            self.c(-1) + sum((self.c(A[i]) * b[i] for i in range(m, 19)), self.R(0))
        ).truncate(prec)
        return e.coeffs() + [self.F(0)] * prec

    def solve(self, res, fixed, ordp):
        """res: slot -> nonzero residue; fixed: slots with Z = 1 exactly. Returns Z (slot -> series mod q^ordp),
        or 'singular'."""
        F, R = self.F, self.R
        Z = {k: R(x) for k, x in res.items()}
        unk = [k for k in res if k not in fixed]
        if not unk or ordp <= 1:
            return Z
        prec = ordp + self.r + 1

        def resid(Zc, j):
            b = self.bs(self.Ys(Zc, prec), prec)
            return [self.G(b, Zc[k], prec)[j] for k in unk]

        r0 = resid(Z, 0)
        assert all(v == 0 for v in r0), "residues are not roots"
        base = resid(Z, 1)
        cols = []
        for l in unk:
            Z2 = dict(Z)
            Z2[l] = Z[l] + self.q
            cols.append([a - c for a, c in zip(resid(Z2, 1), base)])
        n = len(unk)
        M = [[cols[jj][ii] for jj in range(n)] for ii in range(n)]
        Minv = inverse(M, F)
        if Minv is None: return "singular"
        for j in range(1, ordp):
            rv = resid(Z, j) if j > 1 else base
            for i, k in enumerate(unk):
                dl = sum((Minv[i][t] * (-rv[t]) for t in range(n)), F(0))
                Z[k] = Z[k] + R(dl) * self.q ** j
        b = self.bs(self.Ys(Z, prec), prec)
        for k in unk:
            assert all(v == 0 for v in self.G(b, Z[k], prec)[:ordp]), "Newton residual"
        return Z


def run_leaf(eng, assign, l0, fixed_rule):
    """DFS over levels l = l0 .. N-1. assign: slot -> residue (F element). Returns stats."""
    st = {"dead": 0, "survivors": [], "singular": []}

    def ok_labels(a):
        zeros = {k for k, x in a.items() if x == 0}
        cls = {}
        for k, x in a.items():
            if x != 0 and eng.mult.get(x, 1) == 1:
                cls.setdefault(x, []).append(k)
        return labels_ok(zeros, [c for c in cls.values() if len(c) > 1], eng.labs)

    def rec(a, l):
        if l >= eng.N:
            st["survivors"].append({k: str(v) for k, v in a.items()})
            return
        new = [k for k in eng.off if k not in a and eng.gap[k] <= l]
        for vals in product(eng.dom, repeat=len(new)):
            a2 = dict(a)
            a2.update(zip(new, vals))
            if new and not ok_labels(a2):
                continue
            res = {k: x for k, x in a2.items() if x != 0}
            if any(eng.mult.get(x, 1) > 1 for x in res.values()) and not res:
                pass
            fixed = fixed_rule(res)
            Z = eng.solve(res, fixed, l)
            if Z == "singular":
                st["singular"].append(({k: str(v) for k, v in a2.items()}, l))
                continue
            prec = l + 1
            b = eng.bs(eng.Ys(Z, prec), prec)
            e = eng.E(b, prec)
            if any(e[j] != 0 for j in range(l + 1)):
                st["dead"] += 1
                continue
            rec(a2, l + 1)

    rec(assign, l0)
    return st


def parse(s, F):
    z = F.gen()
    if "z" not in s: return F(int(s))
    v = eval(s.replace("^", "**"), {"z": z})
    return v if not isinstance(v, int) else F(v)


def main():
    done = set()
    if os.path.exists(PROG):
        for line in open(PROG):
            done.add(json.loads(line)["idx"])
    if len(sys.argv) > 1 and sys.argv[1] == "status":
        rows = [json.loads(x) for x in open(PROG)] if os.path.exists(PROG) else []
        surv = [x for x in rows if x["survivors"]]
        sing = [x for x in rows if x["singular"]]
        print(
            f"done {len(rows)}/{len(LEAVES)}; leaves with survivors {len(surv)}; with singular branches {len(sing)}"
        )
        for x in surv[:20]:
            print("  SURV", x["idx"], x["J"], x["r"], x["u"], x["survivors"][:2])
        for x in sing[:20]:
            print("  SING", x["idx"], x["J"], x["r"], x["u"], x["singular"][:2])
        return
    only = None if len(sys.argv) < 2 else set(map(int, sys.argv[1].split(",")))
    Gs = groups()
    cache = {}
    out = open(PROG, "a")
    for idx, (J, r, u, d, a) in enumerate(LEAVES):
        if idx in done or (only and idx not in only):
            continue
        key = (tuple(J), r, u)
        if key not in cache:
            for Fl, uu, roots in Gs[r]:
                if r != 9 or str(uu) == u:
                    cache[key] = Eng(J, r, Fl, roots)
                    break
        eng = cache[key]
        assign = {int(k): parse(v, eng.F) for k, v in a.items()}
        if r == 7:
            fixed_rule = lambda res: {k for k, x in res.items() if x == 1}
        else:
            fixed_rule = lambda res: {7}
        st = run_leaf(eng, assign, d, fixed_rule)
        row = dict(
            idx=idx,
            J=J,
            r=r,
            u=u,
            d=d,
            dead=st["dead"],
            survivors=st["survivors"],
            singular=st["singular"],
        )
        out.write(json.dumps(row) + "\n")
        out.flush()
        print(
            idx,
            J,
            r,
            u,
            d,
            "dead",
            st["dead"],
            "surv",
            len(st["survivors"]),
            "sing",
            len(st["singular"]),
            flush=True,
        )


if __name__ == "__main__":
    main()
