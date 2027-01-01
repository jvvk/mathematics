"""Cold check (Claude, independent of route-r1-RH/pairs.py) of the RH1 six-direction inequality on [9.75, 30] deg.

Claim: for alpha in the band and every v, w in [c - alpha, c] (c = 28, 28.5, 30 deg by band), with u = v + alpha,
z = w + alpha, the ordered angles (-b, -z, -w, v, u, b), b = 90 - alpha/2, carry nonnegative masses of total at
least 2 sec(l), l = 30 - alpha/2, whose every prefix and suffix vector sum has norm at most 1 (kernel <= 1 for
atoms spanning at most pi).

Here: solve max sum(m) s.t. the 12 prefix/suffix norms <= 1 by SLSQP at grid points, with no supplied weights,
and report min over (v, w) of optimum / (2 sec l). The V is optimal on this band, so the minimum should be 1
(attained) and never below 1. Numerical: a cold check of the claim, not a certificate.
"""

from __future__ import annotations

import math
import sys

import numpy as np
from scipy.optimize import minimize

D = math.radians


def best_mass(angles: np.ndarray, x0: np.ndarray) -> tuple[float, np.ndarray]:
    U = np.stack([np.cos(angles), np.sin(angles)], axis=1)
    n = len(angles)
    cons = []
    for k in range(1, n + 1):
        cons.append(
            {
                "type": "ineq",
                "fun": (lambda m, k=k: 1 - np.sum((m[:k, None] * U[:k]).sum(0) ** 2)),
            }
        )
        cons.append(
            {
                "type": "ineq",
                "fun": (
                    lambda m, k=k: (
                        1 - np.sum((m[n - k :, None] * U[n - k :]).sum(0) ** 2)
                    )
                ),
            }
        )
    res = minimize(
        lambda m: -m.sum(),
        x0,
        jac=lambda m: -np.ones(n),
        bounds=[(0, None)] * n,
        constraints=cons,
        method="SLSQP",
        options={"ftol": 1e-13, "maxiter": 500},
    )
    # feasibility repair: scale down so every constraint holds exactly
    m = np.maximum(res.x, 0)
    worst = max(np.linalg.norm((m[:k, None] * U[:k]).sum(0)) for k in range(1, n + 1))
    worst = max(
        worst,
        max(
            np.linalg.norm((m[n - k :, None] * U[n - k :]).sum(0))
            for k in range(1, n + 1)
        ),
    )
    m = m / max(worst, 1.0)
    return float(m.sum()), m


def main() -> int:
    bands = [(9.75, 10.0, 28.0), (10.0, 15.0, 28.5), (15.0, 30.0, 30.0)]
    overall = math.inf
    bad = 0
    for lo, hi, c in bands:
        band_min, where = math.inf, None
        for deg in np.linspace(lo, hi, 9):
            al = D(deg)
            b = math.pi / 2 - al / 2
            l = math.pi / 6 - al / 2
            target = 2 / math.cos(l)
            grid = np.linspace(D(c) - al, D(c), 13)
            x0 = np.array([0.5, 0.3, 0.3, 0.3, 0.3, 0.5])
            for i, vv in enumerate(grid):
                for ww in grid[: i + 1]:  # symmetry v <-> w (reflection)
                    ang = np.array([-b, -(ww + al), -ww, vv, vv + al, b])
                    tot, m = best_mass(ang, x0)
                    ratio = tot / target
                    if ratio < band_min:
                        band_min, where = (
                            ratio,
                            (deg, math.degrees(vv), math.degrees(ww)),
                        )
        overall = min(overall, band_min)
        flag = "OK" if band_min >= 1 - 1e-7 else "FAIL"
        bad += flag == "FAIL"
        print(
            f"band {lo}-{hi} (c = {c}): min optimum / (2 sec l) = {band_min:.9f} at alpha, v, w = "
            f"{where[0]:.3f}, {where[1]:.3f}, {where[2]:.3f}  {flag}"
        )
    print(
        "RESULT:",
        "ALL OK" if bad == 0 else f"{bad} FAIL",
        f"(overall min ratio {overall:.9f})",
    )
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
