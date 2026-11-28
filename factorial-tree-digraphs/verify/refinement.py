"""Refinement of Problem 1.23 carried by Theta: cycles(G) = #{STEP moves of P at an m with j_m = 0}.

Equivalently, with the two-variable tree labels a_0 = 1, a_m = t^[j_m = 0] a_{m-1} + q a_{j_m},
    sum_j a_n(j) = sum_{G in G_n} q^{#paths(G)} t^{#cycles(G)}.
Checked through Theta (object by object) and, independently, by summing labels and counting digraphs directly.
"""
from __future__ import annotations

import itertools
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from bijection import all_structures, n_paths, objects, theta  # noqa: E402


def cycles(G: dict, n: int) -> int:
    seen, c = set(), 0
    for v in range(1, n + 1):
        if v in seen:
            continue
        u, path = v, []
        while u in G and u not in seen and u not in path:
            path.append(u)
            u = G[u]
        if u == v and path:
            c += 1
        seen.update(path)
        seen.add(v)
    return c


def zero_steps(j, P) -> int:
    m, k = len(j), 0
    for mv in P:
        if mv == "S":
            k += j[m - 1] == 0
            m -= 1
        else:
            m = j[m - 1]
    return k


def label_poly(n: int) -> Counter:
    """sum_j a_n(j) as {(paths, cycles): coeff}, from the two-variable recurrence alone."""
    total = Counter()
    for j in itertools.product(*[range(m) for m in range(1, n + 1)]):
        a = [Counter({(0, 0): 1})]
        for m in range(1, n + 1):
            new = Counter()
            for (p, c), v in a[m - 1].items():
                new[(p, c + (j[m - 1] == 0))] += v
            for (p, c), v in a[j[m - 1]].items():
                new[(p + 1, c)] += v
            a.append(new)
        total.update(a[n])
    return total


def check(nmax: int) -> None:
    for n in range(1, nmax + 1):
        for j, P in objects(n):
            G = theta(n, j, P)
            assert cycles(G, n) == zero_steps(j, P), (n, j, P)
        rhs = Counter((n_paths(dict(G), n), cycles(dict(G), n)) for G in all_structures(n))
        assert label_poly(n) == rhs, n
        print(f"n={n}: cycles = zero-steps object by object; bivariate polynomial {dict(sorted(rhs.items()))}")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("refusing to run under python -O: the checks are assertions")
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
