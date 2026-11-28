"""Exact rows a_n(k): partitions inside the staircase (n-1, ..., 1) by size.

Reports, per n: unimodality, mode, log-concavity failures, and the smallest gap a(k+1)-a(k) before the mode
(relative to a(k)), which locates the tight spots any injection must handle.

Usage: python3 rows.py NMAX
"""

from __future__ import annotations

import json
import sys


def row(n: int) -> list[int]:
    """Coefficients of partitions lambda with lambda_i <= n - i (rows i = 1..n-1)."""
    m = n - 1
    # f[v][s]: ways to fill rows i..m given lambda_{i-1} = v (cap), total size s. Build from the last row up.
    # Process rows from i = m down to 1; state = value of lambda_i, poly in size.
    # g[v] = generating list for rows i..m with lambda_i = v.
    maxa = n * (n - 1) // 2
    nxt: dict[int, list[int]] = {0: [1]}  # beyond the last row: only lambda = 0 allowed
    for i in range(m, 0, -1):
        cap = n - i
        cur: dict[int, list[int]] = {}
        # prefix sums over next-row values w <= v
        acc = [0] * (maxa + 1)
        for v in range(cap + 1):
            if v in nxt:  # w = v allowed for the next row (w <= v and w <= its own cap)
                for s, c in enumerate(nxt[v]):
                    acc[s] += c
            poly = [0] * (maxa + 1)
            for s in range(maxa + 1 - v):
                if acc[s]:
                    poly[s + v] = acc[s]
            cur[v] = poly
        nxt = cur
    total = [0] * (maxa + 1)
    for p in nxt.values():
        for s, c in enumerate(p):
            total[s] += c
    return total


def analyse(a: list[int]) -> dict:
    mode = max(range(len(a)), key=lambda k: a[k])
    up = all(a[k] <= a[k + 1] for k in range(mode))
    down = all(a[k] >= a[k + 1] for k in range(mode, len(a) - 1))
    lc_fail = [k for k in range(1, len(a) - 1) if a[k] ** 2 < a[k - 1] * a[k + 1]]
    gaps = [(a[k + 1] - a[k]) / a[k] for k in range(1, mode)]
    kmin = min(range(len(gaps)), key=lambda j: gaps[j]) + 1 if gaps else None
    plateaus = [k for k in range(len(a) - 1) if a[k] == a[k + 1]]
    return dict(
        unimodal=up and down,
        mode=mode,
        maxarea=len(a) - 1,
        lc_fail=lc_fail,
        min_rel_gap_before_mode=(kmin, min(gaps)) if gaps else None,
        plateaus=plateaus,
    )


def main() -> None:
    nmax = int(sys.argv[1])
    from math import comb

    for n in range(1, nmax + 1):
        a = row(n)
        assert sum(a) == comb(2 * n, n) // (n + 1), n
        r = analyse(a)
        print(n, json.dumps(r) if n > 3 else r, flush=True)
        if n <= 9:
            print("   ", a)


if __name__ == "__main__":
    main()
