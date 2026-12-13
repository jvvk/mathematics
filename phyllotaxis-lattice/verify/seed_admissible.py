"""Admissibility of the lattice front F(beta, 0) (Definition 2.1).

Builds the three seed disks exactly as in the definition (diameter law d = 1 - h*y with the top seed at
y = 0, up vectors at bearing beta, down vector fixed by vertical closure) and checks that no two disks,
periodic images included, overlap apart from the touching pairs. Asserts:
  * at beta = 0.52, h = 1.9 two images DO overlap (so the definition needs the admissibility clause);
  * for beta in [0.40, 0.52] and h in {1e-9, 1e-4, 0.02, 0.05, 0.08, 0.2} the smallest ratio of centre
    distance to mean diameter over non-touching pairs is above 1.03;
  * at beta = 9/20 and the rates of Theorems B and C it is above 1.42.
Run: python3 -I seed_admissible.py   (exit 0 means every assertion held)
"""
import math


def seed(beta: float, h: float) -> list[tuple[float, float, float]] | float:
    sb = math.sin(beta)

    def build(phi: float):
        ld = 1 / (1 - h * math.sin(phi) / 2)          # |D| = (d0 + d1)/2 with d0 = 1
        p1 = (ld * math.cos(phi), -ld * math.sin(phi)); d1 = 1 - h * p1[1]
        l1 = d1 / (1 + h * sb / 2)                     # |U1| = (d1 + d2)/2
        p2 = (p1[0] + l1 * math.cos(beta), p1[1] + l1 * sb); d2 = 1 - h * p2[1]
        l2 = d2 / (1 + h * sb / 2)                     # |U2| = (d2 + d0')/2
        p3 = (p2[0] + l2 * math.cos(beta), p2[1] + l2 * sb)
        return [(0.0, 0.0, 1.0), (p1[0], p1[1], d1), (p2[0], p2[1], d2)], p3

    lo, hi = 0.0, math.pi / 2 - 1e-9
    for _ in range(200):                               # vertical closure Im(D + U1 + U2) = 0
        mid = (lo + hi) / 2
        if build(mid)[1][1] > 0:
            lo = mid
        else:
            hi = mid
    pts, p3 = build(lo)
    assert abs(p3[1]) < 1e-9, "closure failed"
    lam = p3[0]
    touching = {(0, 1, 0), (1, 0, 0), (1, 2, 0), (2, 1, 0), (2, 0, 1), (0, 2, -1)}
    worst = math.inf
    for i, (xi, yi, di) in enumerate(pts):
        for j, (xj, yj, dj) in enumerate(pts):
            for k in range(-4, 5):
                if (i == j and k == 0) or (i, j, k) in touching:
                    continue
                worst = min(worst, math.hypot(xi - xj - k * lam, yi - yj) / ((di + dj) / 2))
    return worst


bad = seed(0.52, 1.9)
assert bad < 0.94, f"expected overlapping images at beta=.52, h=1.9, got {bad}"
grid = min(seed(b / 1000, h) for b in range(400, 521) for h in (1e-9, 1e-4, 0.02, 0.05, 0.08, 0.2))
assert grid > 1.03, f"seed not admissible on the theorem range: {grid}"
rates = [seed(0.45, h) for h in (2 / 25, 1 / 20, 1 / 50, 0.0002)]
assert min(rates) > 1.42, f"seed not admissible at the certified rates: {rates}"
print(f"OK: overlap at (0.52, 1.9) ratio {bad:.4f}; theorem range min {grid:.4f}; beta=9/20 min {min(rates):.4f}")
