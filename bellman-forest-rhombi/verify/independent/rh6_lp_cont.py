"""Continuous falsification of the round-6 cluster reduction, own code.

Start from the witness bad set (and from variants with a gap split into a cluster of
smaller gaps, or extra small gaps inserted in bridges), then let Nelder-Mead move every
interval endpoint and the displacement direction beta freely, minimising the LP lower
bound of rh6_lp.py. Validity (no two bad directions differing by a) is enforced by a
steep penalty on the measure of B cap (B + a). If the cluster reduction or the spacing
theorem were wrong, some start would descend below E/sin a by more than the LP
discretisation (+2e-7 .. +4e-7 at M=2880, measured in the calibration).
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from rh6_lp import EN, lp_value, witness_bad_set


def overlap(a: float, bad: list[tuple[float, float]]) -> float:
    """Measure of {x in B : x + a in B} mod pi (pairwise interval intersections)."""
    tot = 0.0
    for lo1, hi1 in bad:
        for lo2, hi2 in bad:
            for k in range(-2, 3):
                s = lo1 + a + k * math.pi
                tot += max(0.0, min(hi1 + a + k * math.pi, hi2) - max(s, lo2))
    return tot


def run(stem: str, variant: str, M: int, iters: int) -> dict:
    a, wb = witness_bad_set(stem)
    En = EN[stem]
    bad = [list(x) for x in wb]
    if (
        variant == "split"
    ):  # split the first gap on each side into two with a .15a good piece
        for idx in (0, len(bad) - 1):
            lo, hi = bad[idx]
            mid = (lo + hi) / 2
            bad[idx] = [lo, mid - 0.075 * a]
            bad.append([mid + 0.075 * a, hi])
    elif variant == "insert":  # tiny gaps in the middle of the first bridge each side
        bad.append([bad[0][1] + 0.45 * a, bad[0][1] + 0.55 * a])
        bad.append([bad[-2][0] - 0.55 * a, bad[-2][0] - 0.45 * a])
    elif variant == "cluster":  # replace the first gap by three gaps at spacing .7a
        lo, hi = bad[0]
        bad[0] = [lo, lo + 0.25 * a]
        bad.append([lo + 0.7 * a, lo + 0.95 * a])
        bad.append([lo + 1.4 * a, lo + 1.65 * a])
    bad.sort()
    x0 = np.array([v for iv in bad for v in iv] + [0.0])
    dt = a / 32
    hist: list[float] = []

    def f(x: np.ndarray) -> float:
        iv = [
            (min(x[2 * k], x[2 * k + 1]), max(x[2 * k], x[2 * k + 1]))
            for k in range(len(bad))
        ]
        pen = overlap(a, iv)
        v = lp_value(a, iv, float(x[-1]), M, dt) + 1e3 * pen
        hist.append(v)
        return v

    v0 = f(x0)
    scale = np.array([0.02 * a] * (len(x0) - 1) + [0.002])
    simplex = np.vstack(
        [x0] + [x0 + np.eye(len(x0))[k] * scale[k] for k in range(len(x0))]
    )
    res = minimize(
        f,
        x0,
        method="Nelder-Mead",
        options={
            "initial_simplex": simplex,
            "maxfev": iters,
            "xatol": 1e-9,
            "fatol": 1e-10,
        },
    )
    return {
        "stem": stem,
        "variant": variant,
        "start": v0,
        "best": float(res.fun),
        "E": En,
        "diff": float(res.fun) - En,
        "evals": len(hist),
    }


def main() -> int:
    stem = sys.argv[1]
    M = int(sys.argv[2]) if len(sys.argv) > 2 else 2880
    iters = int(sys.argv[3]) if len(sys.argv) > 3 else 1500
    prog = HERE / f"progress_rh6_lp_cont_{stem}.json"
    done = json.loads(prog.read_text()) if prog.exists() else {}
    for variant in ("witness", "split", "insert", "cluster"):
        if variant in done:
            print(done[variant], flush=True)
            continue
        out = run(stem, variant, M, iters)
        done[variant] = out
        prog.write_text(json.dumps(done, indent=1))
        print(out, flush=True)
    worst = min(d["diff"] for d in done.values())
    print(
        f"{stem}: min over starts of LP - E/sin a = {worst:+.3e} (discretisation floor about +2e-7)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
