"""Cold check (Claude, independent of route-r2-RH2 code) of RH2 on [8.05, 9.75] degrees.

Normalised units (lengths / sin a). Checks:
  1. root (v, d, x) of system (1) by own Newton solve from the report's predictor; F*, the table, a1 and a2;
  2. the arc path: length 2 F*, escape (min_t max(w(t), w(t + a)) >= 1 - tol);
  3. the section-4 measure with independent contacts t1, t2 on the two sides: kernel <= 1, mass >= 2 F*;
  4. the section-5 row tables: for each band and unordered row pair, max atom-only mass (SLSQP, prefix/suffix
     norms <= 1) at sample points vs the target M (2 F* below a2, 2 sec l above); pairs the report routes
     through the arc test are checked with the section-4 measure instead when atoms fall short.
Numerical: a cold check, not a certificate.
"""

from __future__ import annotations

import math
import sys

import numpy as np
from scipy.optimize import fsolve

from rh1_cold import dens_int, escape_margin, mirror, u
from rh1_six import best_mass

R = math.radians
DEG = math.degrees
TOL = 1e-9


def n_(t: float) -> np.ndarray:
    return np.array([-math.sin(t), math.cos(t)])


def funcs(a: float, t: float, d: float, x: float, e_mode: str = "auto") -> dict:
    b = math.pi / 2 - a / 2
    S, C = math.sin(b), math.cos(b)
    q = math.tan((b - t - a) / 2)
    L = -(1 + q * q) / 2
    X, Y = C + S * q, S - C * q
    y = t + d
    U = math.cos(a - d) - q * math.sin(a - d)
    W = 2 * S * math.sin(x) - math.cos(b - y)
    e = max(0.0, t - a - x) if e_mode == "auto" else 0.0
    F = (
        t
        - d
        - x
        + 2 * math.sin(d)
        + X * (2 * math.sin(x) - math.sin(y))
        + Y * math.cos(y)
        - 2 * (e - math.sin(e))
    )
    G = [
        2 * X * math.cos(x) + 1 - 2 * math.cos(e),
        2 * math.cos(d) - 1 - U,
        1 + L * W - U - 2 * (1 - math.cos(e)),
    ]
    return dict(b=b, S=S, C=C, q=q, L=L, X=X, Y=Y, y=y, U=U, W=W, e=e, F=F, G=G)


def predictor(A: float) -> tuple[float, float, float]:
    if A < 9.1:
        z = A - 8.7
        m = min(z, 0) ** 2
        return (
            28.0131 - 0.796 * z + 0.087 * m,
            6.9238 + 0.65 * z - 0.015 * z * z,
            19.24655 + 0.303 * z - 0.04 * m,
        )
    z = A - 9.63
    return 27.2751 - 0.794 * z, 7.5182 + 0.635 * z, 19.5279 + 0.303 * z


def root(a: float) -> tuple[float, float, float]:
    p = [R(c) for c in predictor(DEG(a))]
    sol, info, ier, _ = fsolve(
        lambda z: funcs(a, *z)["G"], p, full_output=True, xtol=1e-15
    )
    resid = max(abs(g) for g in funcs(a, *sol)["G"])
    assert resid < 1e-13 and max(abs(DEG(s - q)) for s, q in zip(sol, p)) < 0.01, (
        "root within 0.01 deg of predictor"
    )
    return tuple(sol)


def Fstar(a: float) -> float:
    v, d, x = root(a)
    return funcs(a, v, d, x)["F"]


def bisect(f, lo, hi, n=80):
    flo = f(lo)
    for _ in range(n):
        mid = (lo + hi) / 2
        if (f(mid) > 0) == (flo > 0):
            lo, flo = mid, f(mid)
        else:
            hi = mid
    return (lo + hi) / 2


def path(a: float):
    v, d, x = root(a)
    f = funcs(a, v, d, x)
    e, q = f["e"], f["q"]
    r, y, s = v - d, v + d, x + 2 * e
    P = np.zeros(2)
    Q = np.array([2 * f["X"], 0.0])
    J = u(s) - math.tan(e / 2) * n_(s)
    H0 = u(r) + math.tan(d / 2) * n_(r)
    T = np.array([f["X"], f["Y"]])
    assert np.allclose(T, u(f["b"]) - q * n_(f["b"]), atol=1e-12)
    assert np.allclose(T, u(v + a) + q * n_(v + a), atol=1e-12)
    half = (
        np.linalg.norm(J - Q)
        + np.linalg.norm(u(s) - J)
        + (r - s)
        + np.linalg.norm(H0 - u(r))
        + np.linalg.norm(T - H0)
    )
    # mirror about the vertical line through X: shift so that line is x = 0
    sh = np.array([f["X"], 0.0])
    pts_r = [Q - sh, J - sh, u(s) - sh, u(r) - sh, H0 - sh, T - sh]
    pts = pts_r + [mirror(p) for p in pts_r]
    arcs = [(P - sh, s, r), (mirror(P - sh), math.pi - r, math.pi - s)]
    return pts, arcs, 2 * half, f["F"]


def side_measure(a: float, t: float, d: float, x: float, regime: int):
    """Atoms (angle, mass) and intervals for one side of the section-4 measure; returns also its mass."""
    f = funcs(a, t, d, x, "auto" if regime == 1 else "zero")
    b, S, e, y = f["b"], f["S"], f["e"], f["y"]
    r, uu = t - d, t + a
    m = f["W"] / math.sin(b - uu)
    k = (math.cos(uu - y) - 2 * math.sin(x) * math.sin(uu)) / math.sin(b - uu)
    cond = (x + 2 * e < r) and (y < uu) and (0 < m < 2 * math.sin(uu - y)) and (k > 0)
    atoms = [(x + e, 2 * math.sin(e)), (t, 2 * math.sin(d)), (uu, m), (b, k)]
    ints = [(x + 2 * e, r)]
    mass = sum(mm for _, mm in atoms) + (r - x - 2 * e)
    return atoms, ints, mass, f["F"], cond


def kernel_max(atoms, ints, n=200001) -> float:
    phi = np.linspace(-math.pi, math.pi, n)
    K = np.zeros_like(phi)
    for ang, mass in atoms:
        K += mass * np.maximum(np.cos(ang - phi), 0)
    for s0, s1 in ints:
        K += dens_int(s0, s1, phi)
    return float(K.max())


def rows(band: str, A: float):
    """Row name -> (parameter range in degrees, function param -> list of inside atoms in degrees)."""
    a = A
    if band == "upper":
        q0 = 35.35
        Q0 = q0 - a
        return {
            "A": ((Q0, 19.65 + a), lambda t: [19.65, 20.45, t, t + a]),
            "B": ((Q0, q0), lambda t: [t - a, t, q0, t + a]),
            "C": ((21, Q0), lambda t: [t, t + a]),
            "D": ((19.36, 21), lambda t: [t, 21, Q0, t + a]),
        }
    Q0, split = (26.0, 20.5) if band == "lower" else (25.85, 20.58)
    return {
        "A": ((Q0, 18.95 + a), lambda t: [19.5, 20.6, t, t + a]),
        "B": ((Q0, Q0 + a), lambda t: [t - a, t, Q0 + a, t + a]),
        "C": ((split, Q0), lambda z: [z, z + a, z + 2 * a]),
        "F": ((0, 0), lambda _: [Q0, Q0 + a]),
        "E": ((18.95, split), lambda z: [z, z + 0.8, z + 1.6, z + a, z + 2 * a]),
    }


ARC_PAIRS = {
    "upper": {("A", "A")},
    "lower": {("A", "A"), ("A", "E"), ("E", "E"), ("C", "E")},
    "last": {("A", "A"), ("A", "E"), ("E", "E")},
}


def main() -> int:
    bad = 0
    table = {
        8.05: (28.567477, 6.495077, 19.032366, 2.2209638468),
        8.1: (28.522141, 6.528490, 19.050076, 2.2206209581),
        8.5: (28.175951, 6.793182, 19.184189, 2.2178704536),
        9.1: (27.695744, 7.181945, 19.367490, 2.2137405157),
        9.4: (27.457676, 7.373080, 19.458245, 2.2116784887),
        9.6: (27.298917, 7.499359, 19.518786, 2.2103048643),
    }
    for A, (vv, dd, xx, MM) in table.items():
        v, d, x = root(R(A))
        M = 2 * funcs(R(A), v, d, x)["F"]
        diffs = (DEG(v) - vv, DEG(d) - dd, DEG(x) - xx, M - MM)
        ok = max(abs(z) for z in diffs[:3]) < 2e-6 and abs(diffs[3]) < 2e-10
        bad += not ok
        print(
            f"  {A:5.2f}: v d x M diffs {diffs[0]:+.1e} {diffs[1]:+.1e} {diffs[2]:+.1e} {diffs[3]:+.1e} {'OK' if ok else 'FAIL'}"
        )
    a1 = bisect(lambda a: (lambda r: r[0] - a - r[2])(root(a)), R(8.5), R(9.0))
    a2 = bisect(
        lambda a: Fstar(a) - 1 / math.cos(math.pi / 6 - a / 2), R(9.5), R(9.651)
    )
    print(
        f"a1 = {DEG(a1):.9f} (report in (8.73171960, 8.73171961)); a2 = {DEG(a2):.9f} (report in (9.62821864, 9.62821865))"
    )
    bad += int(not (8.73171959 < DEG(a1) < 8.73171962))
    bad += int(not (9.62821863 < DEG(a2) < 9.62821866))

    # 2 and 3: path and section-4 measure
    worst = dict(esc=9.0, len=0.0, ker=-9.0, mass=9.0)
    for A in np.linspace(8.05, 9.651, 33):
        a = R(A)
        pts, arcs, length, F = path(a)
        worst["esc"] = min(worst["esc"], escape_margin(pts, arcs, a) - 1)
        worst["len"] = max(worst["len"], abs(length - 2 * F))
        v, d, x = root(a)
        regime = 1 if A <= 9.1 else 2
        lo, hi = (27.1, 20.5 + A) if regime == 1 else (27.12, 28.55)
        if regime == 1 and A < 8.1:
            hi = 20.58 + A
        elif regime == 1 and A < 8.6:
            hi = 20.6 + A
        for t1 in np.linspace(lo, hi, 4):
            for t2 in np.linspace(lo, hi, 4):
                at1, in1, m1, F1, c1 = side_measure(a, R(t1), d, x, regime)
                at2, in2, m2, F2, c2 = side_measure(a, R(t2), d, x, regime)
                atoms = at1 + [(-ang, mm) for ang, mm in at2] + []
                ints = in1 + [(-s1, -s0) for s0, s1 in in2]
                # outer atom b appears once per side already (in at1 and at2)
                K = kernel_max(atoms, ints)
                worst["ker"] = max(worst["ker"], K - 1)
                worst["mass"] = min(worst["mass"], (m1 + m2) - 2 * F)
                if not (c1 and c2) or abs(m1 - F1) > 1e-9 or abs(m2 - F2) > 1e-9:
                    bad += 1
                    print(f"FAIL sec4 conditions at {A:.3f} t = {t1:.2f}, {t2:.2f}")
    print(
        f"path: worst escape margin {worst['esc']:+.1e}, worst |length - 2F*| {worst['len']:.1e}"
    )
    print(
        f"sec4 measure: worst kernel - 1 {worst['ker']:+.1e}, worst mass - 2F* {worst['mass']:+.2e}"
    )
    bad += (
        worst["esc"] < -TOL
        or worst["len"] > 1e-9
        or worst["ker"] > TOL
        or worst["mass"] < -1e-9
    )

    # 4: row pairs
    bands = [("upper", 9.1, 9.75), ("lower", 8.1, 9.1), ("last", 8.05, 8.1)]
    for band, lo, hi in bands:
        for A in np.linspace(lo, hi, 5):
            a = R(A)
            target = 2 / math.cos(math.pi / 6 - a / 2) if a >= a2 else 2 * Fstar(a)
            rw = rows(band, A)
            names = sorted(rw)
            b = 90 - A / 2
            for i, n1 in enumerate(names):
                for n2 in names[i:]:
                    (l1, h1), f1 = rw[n1]
                    (l2, h2), f2 = rw[n2]
                    worst_ratio, where = 9.0, None
                    for p1 in np.linspace(l1, h1, 5):
                        for p2 in np.linspace(l2, h2, 5):
                            angs = sorted(
                                [R(z) for z in f1(p1)]
                                + [-R(z) for z in f2(p2)]
                                + [R(b), -R(b)]
                            )
                            tot, _ = best_mass(np.array(angs), np.full(len(angs), 0.3))
                            if tot / target < worst_ratio:
                                worst_ratio, where = tot / target, (p1, p2)
                    arc = (n1, n2) in ARC_PAIRS[band] or (n2, n1) in ARC_PAIRS[band]
                    status = (
                        "OK"
                        if worst_ratio >= 1 - 1e-7
                        else ("arc-test" if arc else "FAIL")
                    )
                    if status != "OK":
                        print(
                            f"  {band:5s} {A:.3f} {n1}{n2}: atoms-only min ratio {worst_ratio:.6f} at {where[0]:.2f},{where[1]:.2f} -> {status}"
                        )
                    bad += status == "FAIL"
    print("RESULT:", "ALL OK" if bad == 0 else f"{bad} FAIL")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
