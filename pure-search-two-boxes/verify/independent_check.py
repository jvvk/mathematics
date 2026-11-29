if not __debug__:
    raise SystemExit("run without -O: the checks are assert statements")

from fractions import Fraction as F
from itertools import product
import json


def budgets(m):
    p = F(1, m)
    r = p ** (m - 1)
    delta = (m - 1) * r / (1 - r)
    z = (m + p / (1 - p) + delta, 1 / (1 - p) + delta)
    v = 2 + F(1, m - 1) + F(m - 1, m**m - m)
    return p, r, delta, z, v


def periodic_value(prefix, period, p):
    # Sum all survival terms before each action, then sum the repeating
    # block by a geometric series separately for each box.
    c = [0, 0]
    s = [F(0), F(0)]
    for a in prefix:
        for i in (0, 1):
            s[i] += p ** c[i]
        c[a - 1] += 1
    d = [0, 0]
    block = [F(0), F(0)]
    for a in period:
        for i in (0, 1):
            block[i] += p ** d[i]
        d[a - 1] += 1
    if 0 in d:
        return None  # At least one conditional expectation is infinite.
    return tuple(s[i] + p ** c[i] * block[i] / (1 - p ** d[i]) for i in (0, 1))


def census(m, length):
    p, _, _, _, v = budgets(m)
    powers = [p**j for j in range(length + 1)]
    visited, excluded = 0, 0
    survivors = []

    def visit(word, counts, sums):
        nonlocal visited, excluded
        visited += 1
        depth = len(word)
        # All continuations have at least this remaining cost in each box:
        # at most one look at that box per subsequent step.
        lower = [sums[i] + powers[counts[i]] / (1 - p) for i in (0, 1)]
        if max(lower) > v:
            excluded += 2 ** (length - depth)
            return
        if depth == length:
            survivors.append(word)
            return
        next_sums = tuple(sums[i] + powers[counts[i]] for i in (0, 1))
        for a in (1, 2):
            next_counts = list(counts)
            next_counts[a - 1] += 1
            visit(word + str(a), next_counts, next_sums)

    visit('', [0, 0], (F(0), F(0)))
    assert excluded + len(survivors) == 2**length
    if m >= 3:
        pattern = '2'*(m - 1) + '1'*(m - 1)
        expected = ('12' + pattern*length)[:length]
        mirror = expected.translate(str.maketrans('12', '21'))
        assert survivors == sorted([expected, mirror])
    return dict(m=m, depth=length, visited=visited, excluded=excluded,
                survivors=len(survivors))


def periodic_census():
    # Independently enumerate every prefix of lengths 0..4 and every
    # period of lengths 1..10. Duplicate encodings are intentionally kept.
    # Values are evaluated once as rational functions at each requested p.
    prefixes = [w for l in range(5) for w in product((1, 2), repeat=l)]
    periods = [w for l in range(1, 11) for w in product((1, 2), repeat=l)]
    out = []
    for m in range(2, 7):
        p, _, _, _, v = budgets(m)
        best, ties, finite = None, 0, 0
        for prefix in prefixes:
            for period in periods:
                value = periodic_value(prefix, period, p)
                if value is None:
                    continue
                finite += 1
                score = max(value)
                if best is None or score < best:
                    best, ties = score, 1
                elif score == best:
                    ties += 1
        assert best == v
        out.append(dict(m=m, encodings=len(prefixes)*len(periods),
                        finite=finite, minimum=str(best), minimizing_encodings=ties))
    return out


def identities():
    for m in range(3, 121):
        p, r, delta, z, v = budgets(m)
        period = (2,)*(m - 1) + (1,)*(m - 1)
        assert periodic_value((), period, p) == z
        assert periodic_value((1, 2), period, p) == (v, v)
        conjectured = 2 + F(1, m) + F(m**(m - 2) + m - 2,
                                              (m - 1)*(m**(m - 1) - 1))
        assert v == conjectured and v < 3
        assert p**(m - 2) > delta
        for j in range(m - 1):
            # Force the earliest 1 at position j, then minimize box 2 alone.
            value = sum((p**s for s in range(j + 1)), F(0)) + p**j/(1 - p)
            assert value == 1/(1 - p) + p**j and value > z[1]
        for k in range(m - 1):
            # Force the first 2 in the second half of the block after k ones,
            # then minimize box 1 alone.
            word = (2,)*(m - 1) + (1,)*k + (2,)
            count, partial = 0, F(0)
            for a in word:
                partial += p**count
                count += a == 1
            value = partial + p**count/(1 - p)
            assert value == m + p/(1 - p) + p**k and value > z[0]
    return 'PASS: exact values, both value formulas, V<3, and every j/k bound for m=3..120'


if __name__ == '__main__':
    import sys
    if sys.argv[1:] == ['periodic']:
        print(json.dumps(periodic_census(), indent=2))
    else:
        print(identities())
        for m in range(3, 11):
            print(json.dumps(census(m, 4*m)))
        for depth in (62, 202):
            print(json.dumps(census(3, depth)))
        p, r, delta, z, v = budgets(2)
        print('m=2 boundary: p^(m-2) = delta =', delta, '; candidate V =', v)
