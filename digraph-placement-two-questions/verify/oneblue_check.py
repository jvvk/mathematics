"""Reproducible independent checks for the one-blue characterization.

Run: python research.py
Uses the supplied exact short-game canonicalizer; no third-party packages.
"""

from fractions import Fraction as F
from functools import cache
import random

from cgt import DP, ZERO, canon, number, show


@cache
def num(q):
    q = F(q)
    if not q:
        return ZERO
    if q.denominator == 1:
        if q > 0:
            return canon(frozenset({num(q - 1)}), frozenset())
        return canon(frozenset(), frozenset({num(q + 1)}))
    d, p = q.denominator, q.numerator
    return canon(frozenset({num(F(p - 1, d))}),
                 frozenset({num(F(p + 1, d))}))


@cache
def T(a, b, t):
    rights = {num(-b)}
    if t > 1:
        rights.add(T(a, b, t - 1))
    return canon(frozenset({num(-a)}), frozenset(rights))


def candidates(k):
    """Map canonical values to (claimed minimum reds, family parameters)."""
    out = {}

    def add(g, reds, label):
        assert g not in out, (show(g), out.get(g), label)
        out[g] = (reds, label)

    for j in range(k + 1):
        add(num(F(1, 2**j)), j, ('positive', j))
    if k:
        add(ZERO, 1, ('zero',))
    for m in range(1, k):
        add(num(-m), m + 1, ('integer', m))
    for m in range(1, k + 1):
        for j in range(1, k - m + 2):
            add(num(-m + F(1, 2**j)), m + j - 1,
                ('fraction', m, j))
    for b in range(k):
        for a in range(b + 1):
            for t in range(1, k - b + 1):
                add(T(a, b, t), b + t, ('T', a, b, t))
    return out


def witness(label):
    """Closed out-neighborhood bitmasks, with blue vertex 0."""
    family, *p = label
    if family == 'positive':
        j, = p
        N = [1 << i for i in range(j + 1)]
        N[0] = (1 << (j + 1)) - 1
        return N
    if family in ('zero', 'integer'):
        reds = 1 if family == 'zero' else p[0] + 1
        return [1 << i for i in range(reds + 1)]
    if family == 'fraction':
        m, j = p
        # Baseline reds 1..m, killer q=1; auxiliaries m+1..m+j-1.
        k = m + j - 1
        N = [1 << i for i in range(k + 1)]
        aux = sum(1 << i for i in range(m + 1, k + 1))
        N[0] |= aux
        N[1] |= 1 | aux
        return N
    assert family == 'T'
    a, b, t = p
    # Baseline reds 1..b; q=b+1; auxiliaries b+2..b+t.
    k = b + t
    N = [1 << i for i in range(k + 1)]
    aux = sum(1 << i for i in range(b + 2, k + 1))
    N[0] |= sum(1 << i for i in range(a + 1, k + 1))
    N[b + 1] |= 1 | aux
    return N


def invariants(N):
    reds = ((1 << len(N)) - 1) ^ 1

    @cache
    def rho(S):
        if not S:
            return 0
        return 1 + max(rho(S & ~N[r]) for r in range(1, len(N))
                       if S >> r & 1)

    a = rho(reds & ~N[0])
    killers = [r for r in range(1, len(N)) if N[r] & 1]
    b = max((rho(reds & ~N[r]) for r in killers), default=None)
    return a, b


def check(N, candidate_map):
    g = DP(len(N), N, 1).value()
    assert g in candidate_map, (show(g), N)
    minimum, label = candidate_map[g]
    assert minimum <= len(N) - 1
    a, b = invariants(N)
    if b is not None and b >= a:
        assert label[0] == 'T' and label[1:3] == (a, b), (label, a, b, N)
    else:
        assert number(g) is not None, (label, a, b, N)
    return g


def main():
    expected = candidates(4)
    first = {}
    for k in range(5):
        n = k + 1
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
        count = 1 << len(pairs)
        for bits in range(count):
            N = [1 << i for i in range(n)]
            for j, (u, v) in enumerate(pairs):
                if bits >> j & 1:
                    N[u] |= 1 << v
            g = check(N, expected)
            first.setdefault(g, k)
        want = candidates(k)
        assert set(first) == set(want)
        assert all(first[g] == want[g][0] for g in want)
        print(f'exhaustive k={k}: {count} labeled digraphs; '
              f'{len(first)} cumulative values; exact set and minima PASS', flush=True)

    tested = 0
    for g, (minimum, label) in candidates(10).items():
        N = witness(label)
        assert len(N) - 1 == minimum
        assert check(N, candidates(10)) == g, (label, N)
        tested += 1
    print(f'explicit constructions through 10 reds: {tested} values PASS', flush=True)

    rng = random.Random(20261130)
    for k in range(5, 11):
        expected = candidates(k)
        for _ in range(2000):
            n = k + 1
            probability = rng.random()
            N = [1 << i for i in range(n)]
            for u in range(n):
                for v in range(n):
                    if u != v and rng.random() < probability:
                        N[u] |= 1 << v
            check(N, expected)
        print(f'random k={k}: 2000 positions; membership, (a,b), '
              'and lower bounds PASS', flush=True)

    for label in [('T', 1, 3, 2), ('fraction', 2, 3), ('positive', 3)]:
        N = witness(label)
        print(f'example {label}: N={N}; value={show(DP(len(N), N, 1).value())}')


if __name__ == '__main__':
    main()
