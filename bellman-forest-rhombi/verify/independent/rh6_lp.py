"""Falsification test for the round-6 lower bound (thin rhombi), independent of route-r6-RH6.

Width units: a curve escapes the rhombus of angle a iff its bad set
  B = {t mod pi : width(t) < 1}
contains no two directions differing by a (mod pi).

For a curve with displacement direction beta, width(t) <= H(t) := int (V . u_t)_+ ds for
|t - beta| <= pi/2 (the positive variation dominates there, and width <= max(pos, neg)).
H is linear in the velocity measure mu on the circle, and length = mass(mu). Hence for a
fixed valid B and beta,
  LP(B, beta) = min mass(mu)  s.t.  H_mu(t) >= 1 for t good, |t - beta| <= pi/2,
                                    int sin(phi - beta) dmu = 0,
is a lower bound for every escaping curve with that bad set and displacement direction,
and it is attained by sorting velocities (convex chain). So the shortest escaping length in
width units is min over valid B, beta of LP(B, beta). Round 6 claims this equals E/sin a.

This script (1) recomputes the witness bad set from the witness path and checks that the
LP gives E/sin a, and (2) searches over bad sets made of cells of width a/K (no structure
assumed: any valid cell set), looking for LP < E/sin a. Discretisation (finite phi and t
grids) perturbs LP by a small amount, estimated in the calibration step.
"""

from __future__ import annotations

import argparse
import json
import math
import random
import sys
import time
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from rh6_paths import ROUTE, load, width  # own code (shares nothing with the route)

EN = {
    "4.822": 2.243153158195584417,
    "4.7": 2.244039765411450655,
    "4.2": 2.247643099454289281,
    "3.5": 2.252622038117511612,
    "1": 2.270873632122459002,
}


def lp_value(
    a: float, bad: list[tuple[float, float]], beta: float, M: int, dt: float
) -> float:
    """LP(B, beta) with phi on M grid points and good t sampled every dt plus all endpoints."""
    phi = np.arange(M) * (2 * math.pi / M)
    ts = list(np.arange(0.0, math.pi, dt))
    for lo, hi in bad:
        ts += [lo % math.pi, hi % math.pi]
    ts = np.array(ts)

    def is_bad(t: np.ndarray) -> np.ndarray:
        m = np.zeros(t.shape, bool)
        for lo, hi in bad:
            x = np.mod(t - lo, math.pi)
            m |= (x > 1e-15) & (x < (hi - lo) - 1e-15)
        return m

    ts = ts[~is_bad(ts)]
    # representative in [beta - pi/2, beta + pi/2)
    ts = np.mod(ts - beta + math.pi / 2, math.pi) + beta - math.pi / 2
    C = np.cos(phi[None, :] - ts[:, None])
    C[C < 0] = 0.0
    A_ub = csr_matrix(-C)
    b_ub = -np.ones(len(ts))
    A_eq = np.sin(phi - beta)[None, :]
    res = linprog(
        np.ones(M),
        A_ub=A_ub,
        b_ub=b_ub,
        A_eq=A_eq,
        b_eq=[0.0],
        bounds=(0, None),
        method="highs",
    )
    assert res.status == 0, res.message
    return float(res.fun)


def witness_bad_set(stem: str) -> tuple[float, list[tuple[float, float]]]:
    """Bad intervals (width < 1 in width units) of the witness path, mod pi."""
    pts, arcs, _ = load(ROUTE / "paths" / f"{stem}.csv")
    a = math.radians(float(stem))
    n = 2_000_000
    t = np.arange(n) * (math.pi / n)
    w = width(pts, arcs, t) / math.sin(a)
    b = w < 1 - 1e-9
    out = []
    i = 0
    while i < n:
        if b[i]:
            j = i
            while j + 1 < n and b[j + 1]:
                j += 1
            out.append((t[i], t[j] + math.pi / n))
            i = j + 1
        else:
            i += 1
    # merge wrap
    if len(out) > 1 and out[0][0] == 0.0 and abs(out[-1][1] - math.pi) < 1e-9:
        lo, _ = out.pop()
        out[0] = (lo - math.pi, out[0][1])
    return a, out


def valid(a: float, bad: list[tuple[float, float]]) -> bool:
    """No two bad points differ by a mod pi (open intervals)."""
    for lo1, hi1 in bad:
        for lo2, hi2 in bad:
            # differences y - x with x in (lo1,hi1), y in (lo2,hi2): open interval (lo2-hi1, hi2-lo1)
            lo, hi = lo2 - hi1, hi2 - lo1
            for k in range(-2, 3):
                if lo + 1e-12 < a + k * math.pi < hi - 1e-12:
                    return False
    return True


def cells_to_intervals(cells: set[int], delta: float) -> list[tuple[float, float]]:
    out: list[tuple[float, float]] = []
    for i in sorted(cells):
        lo, hi = i * delta, (i + 1) * delta
        if out and abs(out[-1][1] - lo) < 1e-15:
            out[-1] = (out[-1][0], hi)
        else:
            out.append((lo, hi))
    return out


def conflicts(i: int, n: int, delta: float, a: float) -> list[int]:
    """Cells j whose open interval contains a point at distance exactly a (mod pi) from cell i."""
    res = []
    for j in range(n):
        if j == i:
            continue
        lo, hi = (j - i - 1) * delta, (j - i + 1) * delta
        for k in range(-2, 3):
            if lo < a + k * math.pi < hi or lo < -a + k * math.pi < hi:
                res.append(j)
                break
    return res


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("stem")
    ap.add_argument("--calibrate", action="store_true")
    ap.add_argument("--K", type=int, default=8)
    ap.add_argument("--M", type=int, default=2880)
    ap.add_argument("--iters", type=int, default=400)
    ap.add_argument("--starts", type=int, default=4)
    ap.add_argument("--seed", type=int, default=1)
    args = ap.parse_args()
    a, wb = witness_bad_set(args.stem)
    En = EN[args.stem]
    print(f"a = {args.stem} deg, E/sin a = {En:.12f}; witness bad intervals (deg):")
    for lo, hi in wb:
        print(
            f"   ({math.degrees(lo):9.5f}, {math.degrees(hi):9.5f})  length/a = {(hi - lo) / a:.6f}"
        )
    print("   valid:", valid(a, wb))
    if args.calibrate:
        for M, dt in [(1440, a / 16), (2880, a / 32), (5760, a / 64)]:
            t0 = time.time()
            v = lp_value(a, wb, 0.0, M, dt)
            print(
                f"   LP(witness B, beta=0) M={M} dt=a/{round(a / dt)}: {v:.9f}  (E/sin a {En:.9f}, diff {v - En:+.2e}) {time.time() - t0:.1f}s"
            )
        return 0

    # cell search, progress saved per start
    prog = HERE / f"progress_rh6_lp_{args.stem}_K{args.K}.json"
    done = json.loads(prog.read_text()) if prog.exists() else {}
    delta = a / args.K
    n = math.floor(math.pi / delta)  # remainder [n delta, pi) stays good
    conf = [conflicts(i, n, delta, a) for i in range(n)]
    rng = random.Random(args.seed)
    dt = a / (4 * args.K)
    # baseline: witness set rounded outward to cells then repaired -> value of discretised optimum
    for s in range(args.starts):
        key = str(s)
        if key in done:
            print(f"start {s}: done, best {done[key]['best']:.9f}")
            continue
        cells: set[int] = set()
        if s == 0:
            for lo, hi in wb:
                for i in range(n):
                    c0, c1 = i * delta, (i + 1) * delta
                    c0w = c0 if lo >= 0 else c0 - math.pi
                    if (lo - 1e-12 <= c0 and c1 <= hi + 1e-12) or (
                        lo < 0
                        and lo - 1e-12 <= c0 - math.pi
                        and c1 - math.pi <= hi + 1e-12
                    ):
                        cells.add(i)
        else:
            order = list(range(n))
            rng.shuffle(order)
            for i in order:
                if rng.random() < 0.5 and not any(j in cells for j in conf[i]):
                    cells.add(i)

        def val(cs):
            return lp_value(a, cells_to_intervals(cs, delta), 0.0, args.M, dt)

        cur = val(cells)
        best, T = cur, 2e-4
        t0 = time.time()
        for it in range(args.iters):
            new = set(cells)
            i = rng.randrange(n)
            if i in new:
                new.discard(i)
            else:
                new.add(i)
                new -= set(conf[i])
            # greedily make maximal (more bad never hurts)
            for j in rng.sample(range(n), n):
                if j not in new and not any(k in new for k in conf[j]):
                    new.add(j)
            v = val(new)
            if v < cur or rng.random() < math.exp(-(v - cur) / T):
                cells, cur = new, v
                best = min(best, cur)
            T *= 0.99
        assert valid(a, cells_to_intervals(cells, delta))
        done[key] = {
            "best": best,
            "final": cur,
            "cells": sorted(cells),
            "secs": time.time() - t0,
        }
        prog.write_text(json.dumps(done))
        print(
            f"start {s}: best {best:.9f} (E/sin a {En:.9f}, diff {best - En:+.2e}) {time.time() - t0:.0f}s"
        )
    print("min over starts:", min(d["best"] for d in done.values()))
    return 0


if __name__ == "__main__":
    sys.exit(main())
