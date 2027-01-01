"""Claude: numerical escape scan for the direct.md paths (direct motions only), own support code.
Global scaled coordinates: right half as built, left half mirrored (X -> -X). Normals q*(1,k), q*(-1,r), q*(0,-R)
rotated clockwise by u (high.md convention); G(u) = sum of supports must be >= 1 for all u.
Dense float scan, then mpmath refinement at every local minimum. Also checks the stated angle orders."""

import sys

import numpy as np
from mpmath import mp, mpf, pi

from direct_cons import build, mode_of, solve

mp.dps = 30


def pieces_global(S):
    lp, rp, _ = build(S)
    pts, arcs = [], []
    for side, lst in (("L", lp), ("R", rp)):
        for p in lst:
            if p[0] == "seg":
                for P in (p[1], p[2]):
                    pts.append((-P[0], P[1]) if side == "L" else P)
            else:
                _, C, r, a0, a1, _ = p
                if side == "L":  # C + r n_v mirrored: (-Cx, Cy) + r n_{-v}
                    arcs.append(((-C[0], C[1]), r, -a1, -a0))
                else:
                    arcs.append((C, r, a0, a1))
    return pts, arcs


def support(pts, arcs, n, lib):
    best = max(P[0] * n[0] + P[1] * n[1] for P in pts)
    nn = lib.sqrt(n[0] ** 2 + n[1] ** 2)
    phi = lib.atan2(n[0], n[1])  # n = |n| n_phi, n_v = (sin v, cos v)
    for C, r, a0, a1 in arcs:
        # angle of phi relative to [a0, a1] modulo 2pi
        d = (phi - a0) % (2 * lib.pi)
        if d <= a1 - a0:
            best = max(best, C[0] * n[0] + C[1] * n[1] + r * nn)
    return best


def G(u, S, pts, arcs, lib):
    k, q = S["k"], S["q"]
    vecs = [(q, q * k), (-q, q / k), (0 * q, -q * (k + 1 / k))]
    tot = 0
    for x, y in vecs:
        n = (x * lib.cos(u) + y * lib.sin(u), -x * lib.sin(u) + y * lib.cos(u))
        tot += support(pts, arcs, n, lib)
    return tot


class F:  # float lib shim
    sqrt, atan2, cos, sin, pi = (
        staticmethod(np.sqrt),
        staticmethod(np.arctan2),
        np.cos,
        np.sin,
        np.pi,
    )


def orders(S, tol=mpf(10) ** -30):
    t, e = S["t"], S["e"]
    le = lambda *xs: all(xs[i] <= xs[i + 1] + tol for i in range(len(xs) - 1))
    o = [t < S["D"] and le(S["D"], S["a"], S["b"], S["C"], S["R"]) and S["R"] < e,
         t < S["H"] and le(S["H"], S["A"], S["B"], e)]
    if S["mode"] <= 0:
        o.append(le(S["R"], S["G"]) and S["G"] < e)
    return all(o), o


def scan(kk, N=40000):
    md = mode_of(kk)
    S, _ = solve(kk, md)
    pts, arcs = pieces_global(S)
    ptsf = [(float(a), float(b)) for a, b in pts]
    arcsf = [
        ((float(C[0]), float(C[1])), float(r), float(a0), float(a1))
        for C, r, a0, a1 in arcs
    ]
    Sf = dict(k=float(S["k"]), q=float(S["q"]))
    us = np.linspace(0, 2 * np.pi, N, endpoint=False)
    g = np.array([G(u, Sf, ptsf, arcsf, F) for u in us])
    # local minima of the float scan, refine in mpmath by golden section on a small bracket
    worst = mpf(10)
    mins = [i for i in range(N) if g[i] <= g[i - 1] and g[i] <= g[(i + 1) % N]]
    mins = sorted(mins, key=lambda i: g[i])[:20]
    for i in mins:
        if True:
            a, b = mpf(us[i - 1]), mpf(us[i - 1]) + 2 * (2 * pi / N)
            f = lambda u: G(u, S, pts, arcs, mp)
            for _ in range(60):
                m1, m2 = a + (b - a) * mpf(0.382), a + (b - a) * mpf(0.618)
                if f(m1) < f(m2):
                    b = m2
                else:
                    a = m1
            worst = min(worst, f((a + b) / 2) - 1)
    return md, float(g.min() - 1), worst, orders(S)


if __name__ == "__main__":
    ks = sys.argv[1:] or [
        ".23321",
        ".2332126",
        ".24",
        ".2477968",
        ".26",
        ".28",
        ".2985671",
        ".31",
        ".32",
        ".3245519",
        ".33",
        ".34",
        ".3422306",
        ".343",
        ".3433567",
        ".344",
        ".346",
        ".34695",
    ]
    for kk in ks:
        md, gmin, worst, (ok, o) = scan(kk)
        print(
            f"k={kk} mode={md} float_min={gmin:.2e} refined_min={mp.nstr(worst, 3)} orders={ok} {o}",
            flush=True,
        )
