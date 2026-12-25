"""Assert every claim of Theorem 1.1 and Sections 2-4 of the paper against independent computation. Exit 0 only if all hold.

brute force (definition)  ==  Lemma 1 scan  ==  Lemma 3-4 label tree  ==  Theorem (cubic, parametrisation,
Lagrange closed form), and Lemma 5's system eliminates to the cubic.

Lemma numbers in this script follow the working proof: Lemma 1 = paper Lemma 2.1, Lemma 2 = 3.1,
Lemma 3 = 3.2, Lemma 4 = 3.3, Lemma 5 = 4.1; Theorem 2 = paper Theorem 1.2.
"""

import sys

if not __debug__:
    sys.exit("run without -O: the checks are assert statements")
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial

from sympy import expand, symbols

BRUTE_N, SCAN_N, TREE_N, SERIES_N = 8, 14, 14, 20


# ---- definition: theta^{-1} and the arrow pattern, straight from Zhou-Yu Section 1 ----
def hat(p):
    cycles, cur, mx = [], [], 0
    for v in p:
        if v > mx:
            if cur:
                cycles.append(cur)
            cur, mx = [v], v
        else:
            cur.append(v)
    cycles.append(cur)
    return {v: c[(i + 1) % len(c)] for c in cycles for i, v in enumerate(c)}


def contains(p):
    pos, f = {v: i for i, v in enumerate(p)}, hat(p)
    return any(
        pos[c] < pos[b] and f[a] == c
        for a, b, c in combinations(range(1, len(p) + 1), 3)
    )


def brute(n):
    return sum(not contains(p) for p in permutations(range(1, n + 1)))


# ---- Lemma 1: rules (A) and (B), memoised left-to-right scan ----
def scan(n):
    full = (1 << (n + 1)) - 2

    def between(lo, hi):
        return ((1 << hi) - 1) & ~((1 << (lo + 1)) - 1)

    @cache
    def go(used, M, L, maxmid):
        def closes():  # rule (B)
            return L == M or (maxmid < L and not (between(L, M) & ~used))

        if used == full:
            return int(closes())
        total = 0
        for c in range(1, n + 1):
            if used >> c & 1:
                continue
            if c > M:
                if M and not closes():
                    continue
                total += go(used | 1 << c, c, c, 0)
            else:
                if c > L and L != M and between(L, c) & ~used:  # rule (A)
                    continue
                total += go(used | 1 << c, M, c, maxmid if L == M else max(maxmid, L))
        return total

    return go(0, 0, 0, 0)


# ---- Lemmas 3-4: label tree ----
def children(w):
    yield "C" + w  # front gap
    for j, t in enumerate(w):
        # before an N-type RL minimum keeps it; after a cut point drops it
        yield "N" + (w[j:] if t == "N" else w[j + 1 :])


def tree(N):
    level, out = Counter({"C": 1}), [1]
    for _ in range(N - 1):
        nxt = Counter()
        for w, k in level.items():
            for c in children(w):
                nxt[c] += k
        level = nxt
        out.append(sum(level.values()))
    return out


# ---- Theorem ----
x, F, Z = symbols("x F Z")
CUBIC = x**3 * F**3 + (1 - x) * (1 - 2 * x) * F**2 - (2 - 3 * x) * F + 1


def param_series(N):
    """F = 1 + t - t^3 with t = x (1 + t - t^3)/(1 - t), by fixed point on truncated integer series."""

    def mul(a, b):
        return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(N + 1)]

    t = [0] * (N + 1)
    for _ in range(N + 1):
        t3 = mul(mul(t, t), t)
        phi_num = [(1 if k == 0 else 0) + t[k] - t3[k] for k in range(N + 1)]
        acc = [1] + [0] * N
        inv = [0] * (N + 1)
        for _k in range(N + 1):
            inv = [inv[i] + acc[i] for i in range(N + 1)]
            acc = mul(acc, t)
        q = mul(phi_num, inv)
        t = [0] + q[:N]
    t3 = mul(mul(t, t), t)
    return [(1 if k == 0 else 0) + t[k] - t3[k] for k in range(N + 1)]


def lagrange(n):
    m, p = n - 1, [0] * n
    for i in range(n + 1):
        for k in range(n - i + 1):
            if i + 3 * k <= m:
                p[i + 3 * k] += (
                    (-1) ** k
                    * factorial(n)
                    // (factorial(i) * factorial(k) * factorial(n - i - k))
                )
    q = [comb(n + j - 1, j) for j in range(m + 1)]
    pq = [sum(p[i] * q[d - i] for i in range(d + 1)) for d in range(m + 1)]
    c = pq[m] - 3 * (pq[m - 2] if m >= 2 else 0)
    assert c % n == 0
    return c // n


def main():
    assert hat((4, 1, 6, 7, 2, 5, 3)) == {
        4: 1,
        1: 4,
        6: 6,
        7: 2,
        2: 5,
        5: 3,
        3: 7,
    }  # an example of theta^{-1} (Zhou-Yu's example 2537164 is checked in verify_paper.py)
    b = [brute(n) for n in range(1, BRUTE_N + 1)]
    s = [scan(n) for n in range(1, SCAN_N + 1)]
    t = tree(TREE_N)
    assert s[:BRUTE_N] == b, ("Lemma 1", b, s)
    assert t == s[:TREE_N], ("Lemmas 3-4", t, s)
    ser = param_series(SERIES_N)
    assert ser[0] == 1 and ser[1 : SCAN_N + 1] == s, ("parametrisation", ser, s)
    Fs = sum(c * x**k for k, c in enumerate(ser))
    resid = expand(CUBIC.subs(F, Fs))
    assert all(resid.coeff(x, k) == 0 for k in range(SERIES_N + 1)), "cubic"
    assert [lagrange(n) for n in range(1, SERIES_N + 1)] == ser[1:], "Lagrange"
    # Lemma 5: F = 1 + x Z_C, Z_C = F + x F Z_N, Z_N (1 - x Z_N) = F  eliminates to the cubic
    ZN = (F * (1 - x) - 1) / (x**2 * F)
    assert expand((x * ZN**2 - ZN + F) * x**3 * F**2 - CUBIC) == 0, "Lemma 5 system"
    print("ALL CHECKS PASS", ser[1:11])


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
