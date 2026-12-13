"""Five-periodic billiard orbits in the ellipse x^2/4 + y^2 = 1 (Figure 1).

Finds the periodic orbit of rotation number 1/5 by shooting from the end of the major axis,
plus two more orbits of the 1/5 family started elsewhere (same caustic), checks the reflection law
and closure at every vertex, and writes TikZ coordinates to ../paper/figs/fig1-orbits.tex.
Run: python3 -I poncelet.py
"""
from __future__ import annotations

import math
from pathlib import Path

A, B = 2.0, 1.0


def hit(p: tuple[float, float], d: tuple[float, float]) -> tuple[float, float]:
    """Second intersection of the ray p + s d (s > 0) with the ellipse."""
    a = d[0] ** 2 / A**2 + d[1] ** 2 / B**2
    b = 2 * (p[0] * d[0] / A**2 + p[1] * d[1] / B**2)
    s = -b / a  # p lies on the ellipse, so the constant term is zero
    return (p[0] + s * d[0], p[1] + s * d[1])


def reflect(p: tuple[float, float], d: tuple[float, float]) -> tuple[float, float]:
    n = (p[0] / A**2, p[1] / B**2)
    nn = math.hypot(*n)
    n = (n[0] / nn, n[1] / nn)
    k = 2 * (d[0] * n[0] + d[1] * n[1])
    return (d[0] - k * n[0], d[1] - k * n[1])


def orbit(p: tuple[float, float], ang: float, steps: int) -> list[tuple[float, float]]:
    d = (math.cos(ang), math.sin(ang))
    pts = [p]
    for _ in range(steps):
        q = hit(pts[-1], d)
        d = reflect(q, d)
        pts.append(q)
    return pts


def miss(p: tuple[float, float], ang: float) -> float:
    """Wrapped change of the eccentric anomaly after five reflections."""
    q = orbit(p, ang, 5)[-1]
    m = math.atan2(q[1] / B, q[0] / A) - math.atan2(p[1] / B, p[0] / A)
    return (m + math.pi) % (2 * math.pi) - math.pi


def roots(p: tuple[float, float], lo: float, hi: float, n: int = 4000) -> list[float]:
    """All closing angles in (lo, hi): sign changes of miss without a wrap jump, refined by bisection."""
    out = []
    xs = [lo + (hi - lo) * k / n for k in range(n + 1)]
    for x0, x1 in zip(xs, xs[1:]):
        f0, f1 = miss(p, x0), miss(p, x1)
        if f0 == 0 or (f0 > 0) != (f1 > 0) and abs(f0 - f1) < 1.0:
            for _ in range(200):
                xm = (x0 + x1) / 2
                fm = miss(p, xm)
                if (fm > 0) == (f0 > 0):
                    x0, f0 = xm, fm
                else:
                    x1 = xm
            out.append((x0 + x1) / 2)
    return out


def winding(pts: list[tuple[float, float]]) -> int:
    """Total eccentric-anomaly turn of the closed orbit, in full turns (1 or 2 for rotation 1/5, 2/5)."""
    tot = 0.0
    for a, b in zip(pts, pts[1:]):
        d = math.atan2(b[1] / B, b[0] / A) - math.atan2(a[1] / B, a[0] / A)
        tot += d % (2 * math.pi)
    return round(tot / (2 * math.pi))


def check(pts: list[tuple[float, float]]) -> float:
    """Max closure and reflection-law error over the 5 vertices."""
    err = math.dist(pts[0], pts[5])
    for i in range(1, 6):
        p, a, b = pts[i % 5], pts[i - 1], pts[(i + 1) % 5]
        n = (p[0] / A**2, p[1] / B**2)
        ln = math.hypot(*n); n = (n[0] / ln, n[1] / ln)
        u = (a[0] - p[0], a[1] - p[1]); v = (b[0] - p[0], b[1] - p[1])
        lu, lv = math.hypot(*u), math.hypot(*v)
        u = (u[0] / lu, u[1] / lu); v = (v[0] / lv, v[1] / lv)
        # full vector law: the outgoing unit vector is the incoming one reflected in the normal line
        d = 2 * (u[0] * n[0] + u[1] * n[1])
        err = max(err, math.hypot(d * n[0] - u[0] - v[0], d * n[1] - u[1] - v[1]))
    return err


def caustic(pts: list[tuple[float, float]]) -> list[float]:
    """Confocal caustic parameter lambda of each edge: the edge line is tangent to x^2/(A^2-l) + y^2/(B^2-l) = 1."""
    out = []
    for p, q in zip(pts, pts[1:]):
        n = (-(q[1] - p[1]), q[0] - p[0])
        c = n[0] * p[0] + n[1] * p[1]
        out.append((A**2 * n[0] ** 2 + B**2 * n[1] ** 2 - c**2) / (n[0] ** 2 + n[1] ** 2))
    return out


def pick(p: tuple[float, float], lo: float, hi: float, turns: int) -> list[tuple[float, float]]:
    for ang in roots(p, lo, hi):
        pts = orbit(p, ang, 5)
        if check(pts) < 1e-9 and winding(pts) == turns and min(math.dist(pts[i], pts[i + 1]) for i in range(5)) > 0.1:
            return pts
    raise SystemExit(f"no orbit with {turns} turns from {p}")


TOL = 1e-12  # closure and full vector reflection law, on the unrounded floating-point orbits


def main() -> None:
    eps = 1e-3
    start = (A, 0.0)
    one = pick(start, math.pi / 2 + eps, 3 * math.pi / 2 - eps, 1)
    assert check(one) < TOL
    print(f"rotation 1/5 from (2,0): max error {check(one):.2e}")
    extra = []
    for t in (0.45, 0.9):
        p = (A * math.cos(t), B * math.sin(t))
        nrm = math.atan2(p[1] / B**2, p[0] / A**2)  # outward normal angle
        pts = pick(p, nrm + math.pi / 2 + eps, nrm + 3 * math.pi / 2 - eps, 1)
        extra.append(pts)
        assert check(pts) < TOL
        print(f"1/5 orbit from t={t}: max error {check(pts):.2e}")
    lam = [l for pts in [one] + extra for l in caustic(pts)]
    assert max(lam) - min(lam) < 1e-9, lam
    print(f"1/5 family: all 15 edges tangent to the confocal caustic lambda = {lam[0]:.12f}")
    out = Path(__file__).resolve().parent.parent / "paper" / "figs" / "fig1-orbits.tex"
    def path(pts: list[tuple[float, float]], style: str) -> str:
        return f"\\draw[{style}] " + " -- ".join(f"({x:.4f},{y:.4f})" for x, y in pts[:5]) + " -- cycle;\n"
    with out.open("w") as f:
        f.write("% generated by verify/poncelet.py\n")
        for pts in extra:
            f.write(path(pts, "fam"))
        f.write(path(one, "orb"))
    print("wrote", out.name)


if __name__ == "__main__":
    main()
