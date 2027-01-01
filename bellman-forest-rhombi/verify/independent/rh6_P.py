"""Falsification test of the round-6 spacing/count theorems and value (E), own code.

From REPORT s. "Exactness of the separated model", the exact width-unit answer is
  min over (m, z) of  f(m, z) = 2(tan r - r) + sum_i (q_i + y_i - P(tan r, q_i, L_i))
where P(s, t, L) = max over separated lists (gaps l_j in [0, a], bridges g_j >= a, first
and last gap at the anchors, total span L) of the min over cuts of
  D_s(d_1) + sum_j F(u_j, d_{j+1}, g_j) + D_t(u_n).
Round 6 says the max is attained on a restricted family (all full but one, unit bridges but
few, gap count N or N+1) and evaluates it by roots. Here P is computed by general local
optimisation over ALL lengths (any count, any gap <= a, any bridge >= a), at Codex's optimal
(m, z) from samples.txt. If my P exceeds the value implied by E, then E is too large.
Units inside: lengths in units of a, charges in units of a^3.
"""

from __future__ import annotations

import argparse
import math
import random
import sys

import numpy as np
from scipy.optimize import minimize

# angle deg -> (E/sin a, m, z) from route-r6-RH6/samples.txt
SAMPLES = {
    "4.7": (2.244039765411450655, 0.5259033319545949556, 0.0),
    "4.4": (2.246202379799987214, 0.5256211589859012408, 0.0),
    "4.2": (2.247643099454289281, 0.5253719654868701437, 0.0),
    "3.5": (2.252622038117511612, 0.5248692568946428396, 0.0),
    "2.6": (2.259160382937157112, 0.5236148358709393811, 0.0),
    "1": (2.270873632122459002, 0.5226302653204374094, 0.0),
}


class Side:
    def __init__(self, a: float, s: float, t: float, L: float):
        self.a, self.s, self.t, self.L = a, s, t, L / a  # L scaled

    # scaled charges (argument in units of a, value in units of a^3)
    def c(self, z):
        x = self.a * z
        return 2 * (x - math.sin(x)) / self.a**3

    def D(self, slope, d):
        x = self.a * d
        return (x - math.sin(x) + slope * (1 - math.cos(x))) / self.a**3

    def Rexpr(self, u, v, g):
        a = self.a
        U, V, G = a * u, a * v, a * g
        return (
            G
            - math.tan(G / 2) * (math.cos(U) + math.cos(V))
            - (U - math.sin(U) + V - math.sin(V))
        ) / a**3

    def charge(self, l, g, d):
        n = len(l)
        tot = self.D(self.s, d[0]) + self.D(self.t, l[-1] - d[-1])
        for j in range(n - 1):
            u, v = l[j] - d[j], d[j + 1]
            tot += self.c(u) + self.c(v)
            if g[j] < u + v:
                tot += max(0.0, self.Rexpr(u, v, g[j]))
        return tot

    def inner(self, l, g) -> float:
        """min over cuts: convex; epigraph form for the R kinks, SLSQP, several starts."""
        n = len(l)
        m = n - 1

        def obj(x):
            d, R = x[:n], x[n:]
            tot = self.D(self.s, d[0]) + self.D(self.t, l[-1] - d[-1])
            for j in range(m):
                tot += self.c(l[j] - d[j]) + self.c(d[j + 1])
            return tot + float(np.sum(R))

        cons = []
        for j in range(m):
            cons.append(
                {
                    "type": "ineq",
                    "fun": (
                        lambda x, j=j: (
                            x[n + j] - self.Rexpr(l[j] - x[j], x[j + 1], g[j])
                        )
                    ),
                }
            )
        bounds = [(0.0, l[j]) for j in range(n)] + [(0.0, None)] * m
        best = math.inf
        for start in (0.5,):
            x0 = np.array([start * l[j] for j in range(n)] + [0.0] * m)
            x0[0] = min(0.2 * l[0], l[0])
            x0[n - 1] = l[n - 1] * 0.8
            for j in range(m):
                x0[n + j] = max(0.0, self.Rexpr(l[j] - x0[j], x0[j + 1], g[j]))
            res = minimize(
                obj,
                x0,
                method="SLSQP",
                bounds=bounds,
                constraints=cons,
                options={"ftol": 1e-15, "maxiter": 2000},
            )
            if res.success or res.status in (8, 9):
                val = self.charge(l, g, np.clip(res.x[:n], 0, l))
                best = min(best, val)
        if not math.isfinite(best):  # SLSQP failed: direct Nelder-Mead on the exact convex charge
            f = lambda d: self.charge(l, g, np.clip(d, 0, l))
            res = minimize(f, np.array([0.5 * x for x in l]), method="Nelder-Mead",
                           options={"xatol": 1e-12, "fatol": 1e-15, "maxiter": 20000, "adaptive": True})
            best = float(res.fun)
        assert math.isfinite(best)
        return best

    def outer(
        self, n: int, rng: random.Random, starts: int
    ) -> tuple[float, list, list]:
        """max over lengths for count n (>= 2): gaps in [0,1], bridges >= 1, sum = L."""
        free = self.L - n - (n - 1)  # slack beyond full gaps and unit bridges
        best = (-math.inf, None, None)
        m = n - 1

        def unpack(y):
            l = np.clip(y[:n], 0, 1)
            gx = np.abs(y[n:])  # bridge excess
            rest = self.L - l.sum() - (n - 1)
            # distribute: given excess, last bridge takes remainder
            g = 1 + gx
            g[-1] = 1 + rest - gx[:-1].sum() if m >= 1 else 0
            return l, g

        def negval(y):
            l, g = unpack(y)
            if m >= 1 and g[-1] < 1:
                return 1e3 * (1 - g[-1])
            return -self.inner(list(l), list(g))

        room = self.L - (n - 1)
        if room <= 0:
            return best
        inits: list[list[float]] = []
        # structured: all full with the excess on one bridge / spread; one short gap anywhere
        if n <= room:
            ex = room - n
            for pos in range(m):
                inits.append([1.0] * n + [ex if k == pos else 0.0 for k in range(m)])
            inits.append([1.0] * n + [ex / m] * m)
        sh = room - (n - 1)
        if 0 < sh < 1:
            for pos in range(n):
                inits.append([sh if k == pos else 1.0 for k in range(n)] + [0.0] * m)
        for k in range(starts):
            l0 = [1.0 if rng.random() < 0.6 else rng.uniform(0.2, 1.0) for _ in range(n)]
            if sum(l0) > room:
                l0 = [x * room / sum(l0) * rng.uniform(0.85, 1.0) for x in l0]
            rest = room - sum(l0)
            w = [rng.random() for _ in range(m)]
            inits.append(l0 + [rest * wi / sum(w) for wi in w])
        for y0 in inits:
            y = np.array(y0)
            for meth in ("Nelder-Mead", "Nelder-Mead"):
                opts = {"xtol": 1e-12, "ftol": 1e-14, "maxiter": 20000} if meth == "Powell" else \
                    {"xatol": 1e-10, "fatol": 1e-12, "maxiter": 400 * (2 * n), "adaptive": True}
                res = minimize(negval, y, method=meth, options=opts)
                y = res.x
            v = -negval(y)
            if v > best[0]:
                l, g = unpack(y)
                best = (v, list(l), list(g))
        return best


def central(a: float, m: float, z: float):
    b = (math.pi - a) / 2
    C, S = math.cos(b), math.sin(b)
    h = C / S
    D = 2 * math.sqrt(m * m + h * h * z * z)
    s = math.sqrt(D * D - 1)
    r = math.atan(s)
    beta = -math.atan(h * z / m)
    X = (m + z, m - z)
    q = [(Xi - C) / S for Xi in X]
    y = [b - 2 * math.atan(qi) for qi in q]
    L = [y[0] - r - beta, y[1] - r + beta]
    base = 2 * (s - r) + sum(q) + sum(y)
    return s, q, L, base


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("deg")
    ap.add_argument("--m", type=float)
    ap.add_argument("--starts", type=int, default=6)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--n", type=int, nargs="*", help="gap counts to test (default N-1..N+2)")
    args = ap.parse_args()
    En, m, z = SAMPLES[args.deg]
    m = args.m if args.m is not None else m
    z = 0.0 if z is None else z
    a = math.radians(float(args.deg))
    s, q, L, base = central(a, m, z)
    Ptarget = (base - En) / a**3  # P1 + P2 implied by E, scaled
    print(
        f"a={args.deg} deg m={m} z={z}: s={s:.6f} q={q[0]:.6f} L/a={L[0] / a:.6f}; implied P1+P2 = {Ptarget:.12f} (scaled), per side {Ptarget / 2:.12f}"
    )
    rng = random.Random(args.seed)
    side = Side(a, s, q[0], L[0])
    T = L[0] / a
    N = math.floor((T + 1) / 2)
    overall = -math.inf
    for n in (args.n or range(max(2, N - 1), N + 3)):
        if T < 2 * n - 1 - 1e-12 - n:  # need sum of lengths >= n-1 bridges
            pass
        v, l, g = side.outer(n, rng, args.starts)
        overall = max(overall, v)
        lp = " ".join(f"{x:.6f}" for x in (l or []))
        gp = " ".join(f"{x:.6f}" for x in (g or []))
        print(flush=True, end="")
        print(f"  n={n}: max P = {v:.12f}  gaps [{lp}]  bridges [{gp}]")
    print(
        f"  best general P per side = {overall:.12f}; implied by E {Ptarget / 2:.12f}; diff {overall - Ptarget / 2:+.3e}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
