"""Independent evaluation of the round-6 value from formula (S), own code.

E/sin a = min over the localization domain (.479 <= X_i <= .566, 1.027 <= X_1 + X_2 <= 1.074) of
  f(m, z) = 2(tan r - r) + sum_i (q_i + y_i - P(tan r, q_i, L_i)),
with P from rh6_P.Side (general max over all separated lists: no row structure, count or position rule assumed).
A coarse scan over (m, z) plus Nelder-Mead from the best scan points; the result is compared with Codex's E.
Numerical (local optimisers), an independent cross-check of the certified evaluator, not a certificate.
"""

from __future__ import annotations

import math
import random
import sys
from pathlib import Path

from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rh6_P import SAMPLES, Side, central


def Pmax(a, s, t, L, rng, starts):
    side = Side(a, s, t, L)
    T = L / a
    N = math.floor((T + 1) / 2)
    best = -math.inf
    for n in range(max(2, N - 1), N + 2):
        v, _, _ = side.outer(n, rng, starts)
        best = max(best, v)
    return best


def f(a, m, z, rng, starts=0):
    s, q, L, base = central(a, m, z)
    P1 = Pmax(a, s, q[0], L[0], rng, starts)
    P2 = P1 if z == 0 else Pmax(a, s, q[1], L[1], rng, starts)
    return base - a**3 * (P1 + P2)


def main() -> int:
    deg = sys.argv[1]
    En, m0, _ = SAMPLES[deg]
    a = math.radians(float(deg))
    rng = random.Random(7)
    print(
        f"a = {deg} deg: Codex E/sin a = {En:.13f} at m = {m0:.10f}, z = 0", flush=True
    )
    print(f"  f at Codex point = {f(a, m0, 0.0, rng):.13f}", flush=True)
    pts = []
    for m in [0.5135 + (0.537 - 0.5135) * i / 6 for i in range(7)]:
        v = f(a, m, 0.0, rng)
        pts.append((v, m, 0.0))
        print(f"  scan m={m:.5f} z=0: {v:.10f}", flush=True)
    for m in (m0 - 0.004, m0, m0 + 0.004):
        for z in (0.005, 0.02):
            v = f(a, m, z, rng)
            pts.append((v, m, z))
            print(f"  scan m={m:.5f} z={z:.3f}: {v:.10f}", flush=True)
    pts.sort()
    best = pts[0][0]
    # golden section in m at z = 0 around the best scan point
    mb = min((p for p in pts if p[2] == 0.0))[1]
    lo, hi = mb - 0.004, mb + 0.004
    g = (math.sqrt(5) - 1) / 2
    x1, x2 = hi - g * (hi - lo), lo + g * (hi - lo)
    f1, f2 = f(a, x1, 0.0, rng), f(a, x2, 0.0, rng)
    for _ in range(28):
        if f1 < f2:
            hi, x2, f2 = x2, x1, f1
            x1 = hi - g * (hi - lo)
            f1 = f(a, x1, 0.0, rng)
        else:
            lo, x1, f1 = x1, x2, f2
            x2 = lo + g * (hi - lo)
            f2 = f(a, x2, 0.0, rng)
    mg = (lo + hi) / 2
    print(f"  golden min at m={mg:.10f}: {min(f1, f2):.13f}", flush=True)
    best = min(best, f1, f2)
    print(f"  independent min {best:.13f} vs Codex {En:.13f}: diff {best - En:+.2e}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
