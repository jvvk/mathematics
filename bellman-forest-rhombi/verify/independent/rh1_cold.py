"""Cold check (Claude, independent of route-r1-RH code) of RH1 on [30, 60] degrees.

Normalised units: rhombus with acute angle alpha, lengths divided by sin(alpha), so the forest is the
intersection of two unit-width strips whose normals differ by alpha. A path escapes iff for every direction t,
max(w(t), w(t+alpha)) >= 1, where w is the path's width.

Checks, at each alpha on a grid:
  1. parameters from the report's formulas (own root-finding), and M from formula (3);
  2. the constructed path: its length equals M, and it escapes (min over t of max(w(t), w(t+alpha)) >= 1 - tol);
  3. the measure (masses 2 sin d at +-p, cos a / S at +-b, unit density on +-[y, a]): total mass equals M and
     the kernel K(phi) = int (u_phi . u_t)_+ dmu(t) is at most 1 + tol for all phi;
  4. the competitor cases: a - p <= alpha/2 (so gaps g >= alpha/2 are handled by shifting), and for
     0 < g < alpha/2 the four-atom measure (r at +-(B - alpha), 1 - r at +-B) gives 2 / sup K > M at the
     worst g on a grid (the report only substitutes endpoint values).
Numerical (float64 grids, mpmath roots): a cold check, not a certificate.
"""

from __future__ import annotations

import itertools
import math
import sys

import numpy as np
from mpmath import mp

mp.dps = 30
PI = math.pi
TOL = 1e-9


def u(t: float) -> np.ndarray:
    return np.array([math.cos(t), math.sin(t)])


def v(t: float) -> np.ndarray:
    return np.array([-math.sin(t), math.cos(t)])


def base(alpha: float) -> tuple[float, float, float, float, float]:
    h = alpha / 2
    b = PI / 2 - h
    p = b - alpha
    return h, b, p, math.sin(b), math.cos(b)


def params_arc(alpha: float) -> dict:
    """Regime alpha1..60: largest x in [0, pi/6] with F(x) >= 0."""
    h, b, p, S, C = base(alpha)

    def pieces(x: float) -> dict:
        d = max(p - x, 0.0)
        y = x + 2 * d
        a = b - math.acos(2 * S * math.sin(x))
        Delta = (2 * math.cos(d) - 1) / math.cos(x)
        q = math.tan((b - a) / 2)
        X = C + S * q
        return dict(x=x, d=d, y=y, a=a, Delta=Delta, q=q, X=X, F=2 * X - Delta)

    if pieces(PI / 6)["F"] >= 0:
        x = PI / 6
    else:
        lo, hi = 0.0, PI / 6
        assert pieces(lo)["F"] > 0
        for _ in range(200):
            mid = (lo + hi) / 2
            if pieces(mid)["F"] >= 0:
                lo = mid
            else:
                hi = mid
        x = lo
    r = pieces(x)
    r["M"] = 2 * (2 * math.sin(r["d"]) + r["a"] - r["y"] + math.cos(r["a"]) / S)
    return r


def params_two(alpha: float) -> dict:
    """Regime 30..alpha1: closed form d, linear system (1)."""
    h, b, p, S, C = base(alpha)
    d = math.atan(-math.cos(b + p) / (2 * math.sin(alpha) + math.sin(b + p)))
    x, y = p - d, p + d
    A = np.array(
        [
            [math.sin(p + x), 2 * math.sin(y) * math.cos(p)],
            [math.sin(b + x), math.sin(b + y)],
        ]
    )
    L, R = np.linalg.solve(A, np.ones(2))
    Delta = 2 * (L * math.sin(x) + R * math.sin(y))
    Y = 2 * math.cos(d) - Delta * math.cos(x)
    M = 2 * (2 * math.sin(d) + math.cos(y) / S)
    return dict(x=x, d=d, y=y, a=y, L=L, R=R, Delta=Delta, Y=Y, M=M)


def alpha1() -> float:
    f = lambda al: params_two(al)["Y"] - 1
    lo, hi = math.radians(36), math.radians(37)
    assert f(lo) > 0 > f(hi)
    for _ in range(200):
        mid = (lo + hi) / 2
        (lo, hi) = (mid, hi) if f(mid) > 0 else (lo, mid)
    return lo


# ---------- geometry: paths as point sets plus arcs ----------


def support(
    points: list[np.ndarray],
    arcs: list[tuple[np.ndarray, float, float]],
    th: np.ndarray,
) -> np.ndarray:
    ut = np.stack([np.cos(th), np.sin(th)], axis=1)
    s = np.full(th.shape, -np.inf)
    for P in points:
        s = np.maximum(s, ut @ P)
    for c, s0, s1 in arcs:
        rel = np.mod(th - s0, 2 * PI)
        inside = rel <= (s1 - s0)
        val = np.where(inside, 1.0, np.maximum(np.cos(s0 - th), np.cos(s1 - th)))
        s = np.maximum(s, ut @ c + val)
    return s


def width(points, arcs, th):
    return support(points, arcs, th) + support(points, arcs, th + PI)


def escape_margin(points, arcs, alpha: float, n: int = 200001) -> float:
    th = np.linspace(0, PI, n)
    return float(
        np.min(np.maximum(width(points, arcs, th), width(points, arcs, th + alpha)))
    )


def mirror(P: np.ndarray) -> np.ndarray:
    return np.array([-P[0], P[1]])


def path_two(alpha: float, r: dict):
    Q = np.array([r["Delta"] / 2, 0.0])
    H = Q + r["L"] * v(r["x"])
    T = H + r["R"] * v(r["y"])
    pts = [Q, H, T, mirror(H), mirror(Q)]
    length = 2 * (r["L"] + r["R"])
    return pts, [], length, abs(T[0])


def path_arc(alpha: float, r: dict):
    h, b, p, S, C = base(alpha)
    P = np.array([-r["Delta"] / 2, 0.0])
    Q = -P
    x, y, a, d, q = r["x"], r["y"], r["a"], r["d"], r["q"]
    H = P + u(y) - math.tan(d / 2) * v(y)
    A0, A1 = P + u(y), P + u(a)
    T = P + u(a) + q * v(a)
    T2 = P + u(b) - q * v(b)
    assert np.allclose(T, T2, atol=1e-12), "T two expressions"
    HQ = H - Q
    # H - Q should be a positive multiple of v_x
    cross = HQ[0] * v(x)[1] - HQ[1] * v(x)[0]
    assert abs(cross) < 1e-10 and HQ @ v(x) > 0, "H-Q direction"
    half = (
        np.linalg.norm(H - Q)
        + np.linalg.norm(A0 - H)
        + (a - y)
        + np.linalg.norm(T - A1)
    )
    join = 2 * T[0] if T[0] > 0 else 0.0
    # left half is the mirror image: points mirrored, arc centre Q with angles [pi - a, pi - y]
    pts = [Q, H, A0, A1, T, mirror(T), mirror(A1), mirror(A0), mirror(H), P]
    arcs = [(P, y, a), (Q, PI - a, PI - y)]
    # T must satisfy T_x >= 0 (horizontal join length 2 T_x = F)
    return pts, arcs, 2 * half + join, T[0]


# ---------- the measure ----------


def dens_int(s0: float, s1: float, phi: np.ndarray) -> np.ndarray:
    """int_{s0}^{s1} (cos(t - phi))_+ dt, for intervals shorter than pi."""
    tot = np.zeros_like(phi)
    for k in (-1, 0, 1):
        c = phi + 2 * PI * k
        lo = np.maximum(s0, c - PI / 2)
        hi = np.minimum(s1, c + PI / 2)
        ok = hi > lo
        tot += np.where(
            ok, np.sin(np.where(ok, hi, 0) - c) - np.sin(np.where(ok, lo, 0) - c), 0.0
        )
    return tot


def kernel(alpha: float, r: dict, n: int = 400001) -> tuple[float, float]:
    h, b, p, S, C = base(alpha)
    m = 2 * math.sin(r["d"])
    k = math.cos(r["a"]) / S
    phi = np.linspace(-PI, PI, n)
    K = np.zeros_like(phi)
    for ang, mass in ((p, m), (-p, m), (b, k), (-b, k)):
        K += mass * np.maximum(np.cos(ang - phi), 0)
    K += dens_int(r["y"], r["a"], phi) + dens_int(-r["a"], -r["y"], phi)
    mass = 2 * m + 2 * k + 2 * (r["a"] - r["y"])
    return float(K.max()), mass


def supK_atoms(angles, masses) -> float:
    best = 0.0
    for sel in itertools.product((0, 1), repeat=len(angles)):
        vsum = sum(
            (mk * u(a) for a, mk, s in zip(angles, masses, sel) if s), np.zeros(2)
        )
        best = max(best, float(np.linalg.norm(vsum)))
    return best


def small_gap_bound(alpha: float) -> float:
    """min over g in (0, alpha/2] of 2 / sup K for the four-atom measure, with r as in the report."""
    r_ = 0.34 if alpha <= math.radians(45) else 0.15
    worst = math.inf
    for g in np.linspace(1e-9, alpha / 2, 401):
        B = PI / 2 - g / 2
        t = B - alpha
        sk = supK_atoms([t, -t, B, -B], [r_, r_, 1 - r_, 1 - r_])
        worst = min(worst, 2 / sk)
    return worst


def main() -> int:
    a1 = alpha1()
    print(f"alpha1 = {math.degrees(a1):.12f} deg (report 36.374099323568)")
    bad = 0
    # agreement of the two regimes at alpha1
    m2, ma = params_two(a1)["M"], params_arc(a1)["M"]
    print(f"M at alpha1: two-segment {m2:.15f}, arc {ma:.15f}, diff {m2 - ma:.2e}")
    bad += abs(m2 - ma) > 1e-9
    table = {
        35: 1.194342923248,
        38: 1.278047867540,
        40: 1.330361755346,
        45: 1.452695351850,
        46: 1.475809550598,
        50: 1.562377438849,
        60: 1.732050807569,
        30: 1.035276180410,
    }
    worst_esc, worst_len, worst_ker, worst_mass, worst_gap = 1e9, 0.0, 0.0, 0.0, 1e9
    grid = list(np.arange(30.0, 60.0001, 0.25)) + [math.degrees(a1)]
    for deg in sorted(grid):
        al = math.radians(deg)
        h, b, p, S, C = base(al)
        if al <= a1:
            r = params_two(al)
            pts, arcs, length, tx = path_two(al, r)
            assert abs(tx) < 1e-9, "T on the vertical axis"
        else:
            r = params_arc(al)
            pts, arcs, length, tx = path_arc(al, r)
            assert tx >= -1e-12, "T_x >= 0"
        M = r["M"]
        esc = escape_margin(pts, arcs, al)
        K, mass = kernel(al, r)
        worst_esc = min(worst_esc, esc - 1)
        worst_len = max(worst_len, abs(length - M))
        worst_ker = max(worst_ker, K - 1)
        worst_mass = max(worst_mass, abs(mass - M))
        ok = (
            esc >= 1 - TOL
            and abs(length - M) < 1e-9
            and K <= 1 + TOL
            and abs(mass - M) < 1e-9
        )
        # competitor cases
        if al > a1:
            ok &= (r["a"] - p) <= al / 2 + 1e-12
            sg = small_gap_bound(al)
            worst_gap = min(worst_gap, sg - M)
            ok &= sg > M
        if int(round(deg)) in table and abs(deg - round(deg)) < 1e-9:
            E = math.sin(al) * M
            dE = E - table[int(round(deg))]
            print(f"  {deg:5.1f} deg  E = {E:.12f}  report diff {dE:+.1e}")
            ok &= abs(dE) < 1e-11
        if not ok:
            bad += 1
            print(
                f"FAIL at {deg:.3f}: esc {esc:.3e} len {length - M:.2e} K {K:.12f} mass {mass - M:.2e}"
            )
    # g = 0 cases (hand): sqrt5 and 6 / sqrt(max norm^2)
    print(
        f"worst escape margin {worst_esc:+.2e}; worst |length - M| {worst_len:.1e}; "
        f"worst kernel - 1 {worst_ker:+.2e}; worst |mass - M| {worst_mass:.1e}; "
        f"worst small-gap margin 2/supK - M {worst_gap:+.4f}"
    )
    print(
        f"30 deg: sqrt6 - sqrt2 = {math.sqrt(6) - math.sqrt(2):.12f}; 60 deg: sqrt3 = {math.sqrt(3):.12f}"
    )
    print("RESULT:", "ALL OK" if bad == 0 else f"{bad} FAIL")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
