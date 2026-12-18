"""Independent re-check of every step of Ruckle's conjecture for r = n - k <= 6 in the finite band.

Written separately from check.py and verify_all.py and shares no code with them (Claude Opus 5.5, 18 Dec 2026).
Differences on purpose:
  * the step table (h_j, v_j) of g(n, k, .) is computed here from the definition, evaluating g at every
    candidate threshold m/t, not by the running maximum used in check.gsteps;
  * the Gale up-sets U[q] and down-sets D[q] are built by a recursion over immediate neighbours
    (raise or lower one coordinate by one), not by componentwise comparison of all pairs;
  * the certificate tree is walked with an explicit stack, not by recursion;
  * no numpy; plain Python integers as bit sets and fractions.Fraction for all leaf arithmetic.

It checks the certificate format and rules of Section 4.2 of the paper:
  propagation: while slack = |I|+|A|-N >= 0, move every S_i in A with |D[i] & A| > slack into I;
  ('C',)          : |I| + |A| < N;
  ('L', (y, mu))  : supp y within I, y >= 0, mu >= 0, len(mu) = n-1,
                    col_j = sum_{S ∋ j} y_S + mu_j - mu_{j-1} <= 1 for all j (mu_0 = mu_n = 0), sum y >= H;
  ('B', Q)        : Q in A; include child (I | (U[Q] & A), A & ~U[Q]) first, then exclude child (I, A & ~D[Q]).
The whole list must be consumed.

Usage: python3 recheck_independent.py <certs_dir> [rmin rmax]     (default r = 1..6)
Prints one line per step and, at the end, RECHECK PASSED or RECHECK FAILED.
"""

from __future__ import annotations

import os
import pickle
import sys
import time
from fractions import Fraction
from itertools import combinations
from math import comb


class Reject(Exception):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise Reject(msg)


# ---------- the conjectured value function ----------


def spread_value(n: int, k: int, m: int, t: int) -> int:
    """Number of k-subsets of [n] meeting a fixed m-set in at least t points."""
    return sum(comb(m, i) * comb(n - m, k - i) for i in range(t, min(m, k) + 1))


def g(n: int, k: int, h: Fraction) -> int:
    best = 0
    for m in range(1, n + 1):
        for t in range(1, min(m, k) + 1):
            if Fraction(m, t) <= h:
                best = max(best, spread_value(n, k, m, t))
    return best


def step_table(n: int, k: int) -> list[tuple[Fraction, int]]:
    """Jump points h_0 < ... < h_L of g(n,k,.) with the value taken from each jump on."""
    cands = sorted(
        {Fraction(m, t) for m in range(1, n + 1) for t in range(1, min(m, k) + 1)}
    )
    table: list[tuple[Fraction, int]] = []
    for h in cands:
        v = g(n, k, h)
        if not table or v != table[-1][1]:
            table.append((h, v))
    return table


# ---------- Gale order by neighbour recursion ----------


def gale_sets(n: int, k: int):
    sets = list(combinations(range(n), k))
    pos = {s: i for i, s in enumerate(sets)}

    def lower_neighbours(
        s,
    ):  # one coordinate raised by one: T just below S in the Gale order
        for i in range(k):
            nxt = s[i + 1] if i + 1 < k else n
            if s[i] + 1 < nxt:
                yield s[:i] + (s[i] + 1,) + s[i + 1 :]

    def upper_neighbours(s):  # one coordinate lowered by one: T just above S
        for i in range(k):
            prv = s[i - 1] if i > 0 else -1
            if s[i] - 1 > prv:
                yield s[:i] + (s[i] - 1,) + s[i + 1 :]

    # D[S] = {S} ∪ union of D[T] over lower neighbours T. Lower neighbours have larger coordinate sum,
    # so process in decreasing coordinate sum. U is symmetric.
    order = sorted(range(len(sets)), key=lambda i: -sum(sets[i]))
    down = [0] * len(sets)
    for i in order:
        b = 1 << i
        for t in lower_neighbours(sets[i]):
            b |= down[pos[t]]
        down[i] = b
    up = [0] * len(sets)
    for i in reversed(order):
        b = 1 << i
        for t in upper_neighbours(sets[i]):
            b |= up[pos[t]]
        up[i] = b
    return sets, pos, up, down


# ---------- certificate walk ----------


def check_certificate(cert: dict) -> int:
    n, k, N, H, tree = (
        cert["n"],
        cert["k"],
        cert["N"],
        Fraction(cert["H"]),
        cert["tree"],
    )
    sets, pos, up, down = gale_sets(n, k)
    M = len(sets)
    ptr = 0
    count = 0
    stack = [(0, (1 << M) - 1)]
    while stack:
        I, A = stack.pop()
        count += 1
        while True:
            slack = I.bit_count() + A.bit_count() - N
            if slack < 0:
                break
            forced = 0
            rest = A
            while rest:
                low = rest & -rest
                i = low.bit_length() - 1
                rest ^= low
                if (down[i] & A).bit_count() > slack:
                    forced |= low
            if forced == 0:
                break
            I |= forced
            A &= ~forced
        require(ptr < len(tree), "tree ended early")
        entry = tree[ptr]
        ptr += 1
        kind = entry[0]
        if kind == "C":
            require(len(entry) == 1, "malformed C")
            require(I.bit_count() + A.bit_count() < N, "count leaf fails")
        elif kind == "L":
            y, mu = entry[1]
            mu = [Fraction(v) for v in mu]
            require(len(mu) == n - 1 and all(v >= 0 for v in mu), "bad mu")
            col = [Fraction(0)] * n
            total = Fraction(0)
            for S, v in y.items():
                S = tuple(S)
                require(S in pos, "dual on a non-k-set")
                require((I >> pos[S]) & 1 == 1, "dual on a set not in I")
                v = Fraction(v)
                require(v >= 0, "negative dual")
                total += v
                for j in S:
                    col[j] += v
            for j in range(n):
                col[j] += (mu[j] if j < n - 1 else 0) - (mu[j - 1] if j > 0 else 0)
            require(all(c <= 1 for c in col), "dual infeasible")
            require(total >= H, "dual value below H")
        elif kind == "B":
            Q = tuple(entry[1])
            require(Q in pos, "branch on a non-k-set")
            q = pos[Q]
            require((A >> q) & 1 == 1, "branch set not available")
            stack.append((I, A & ~down[q]))  # exclude child, processed second
            stack.append(
                (I | (up[q] & A), A & ~up[q])
            )  # include child, processed first
        else:
            raise Reject(f"unknown entry {kind!r}")
    require(ptr == len(tree), "unused tree entries")
    return count


# ---------- classify and check every step of the band ----------


def band(r: int) -> range:
    return range(r + 2, 4 * r) if r <= 5 else range(r + 2, 3 * r + 2)


def main() -> int:
    certs = sys.argv[1]
    rmin, rmax = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (1, 6)
    failed = 0
    t0 = time.time()
    for r in range(rmin, rmax + 1):
        for n in band(r):
            k = n - r
            table = step_table(n, k)
            assert table[0][0] == 1 and table[-1] == (Fraction(n, k), comb(n, k))
            for j in range(len(table) - 1):
                N, H = table[j][1] + 1, table[j + 1][0]
                tag = f"({n},{k},{j}) N={N} H={H}"
                f = os.path.join(certs, f"cert_{n}_{k}_{j}.pkl")
                if n % k == 0:
                    print(tag, "k|n (Baranyai)")
                elif os.path.exists(f):
                    with open(f, "rb") as fh:
                        cert = pickle.load(fh)
                    try:
                        require(
                            (cert["n"], cert["k"], cert["N"]) == (n, k, N)
                            and Fraction(cert["H"]) == H,
                            "certificate is for a different step",
                        )
                        t = time.time()
                        nodes = check_certificate(cert)
                        print(
                            tag,
                            f"certificate accepted, {nodes} nodes, {time.time() - t:.1f}s",
                            flush=True,
                        )
                    except Reject as e:
                        print(tag, "CERTIFICATE REJECTED:", e, flush=True)
                        failed += 1
                elif H == 2 and N == comb(n - 1, k - 1) + 1 and n >= 2 * k:
                    print(tag, "EKR")
                elif (n, k) == (3, 2):
                    print(tag, "by hand (triangle)")
                elif n % r == 0 and len(table) == 2:
                    print(tag, "r|n (Lemma 3.3)")
                else:
                    print(tag, "NOT COVERED")
                    failed += 1
    print(f"total {time.time() - t0:.0f}s")
    print("RECHECK PASSED" if failed == 0 else f"RECHECK FAILED ({failed})")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
