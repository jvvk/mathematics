"""Exact checks for K4. Run with Python 3.10+ and no third-party packages."""
import csv
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O so that all checks are active.")

LETTERS = "0123"
DISTINCT = [p for p in permutations(LETTERS) if p[0] != "0"]
DERANGEMENTS = [p for p in DISTINCT if all(a != b for a, b in zip(p, LETTERS))]
TOURS = ["".join(t) for t in permutations("123")]
SHORT = dict.fromkeys("12333 13201 21333 23120 31210 32102".split(), 1)
DU = F(12807463810438121, 3595453372691024)


def counts(law, prior):
    """S[t] counts weighted triples (u,v,permutation) surviving t moves."""
    h = len(next(iter(law)))
    assert all(len(w) == h and set(w) <= set(LETTERS) and n > 0 for w, n in law.items())
    # For a pair (a,b), the corresponding mask keeps p with a != p[b].
    masks = [[sum(1 << i for i, p in enumerate(prior) if p[b] != a)
              for b in range(4)] for a in LETTERS]
    words = [(tuple(map(int, w)), n) for w, n in law.items()]
    full = (1 << len(prior)) - 1
    s = [len(prior) * sum(law.values())**2] + [0] * h
    for i, (u, m) in enumerate(words):
        rows = [masks[a] for a in u]
        for j in range(i + 1):
            v, n = words[j]
            # Swapping the words inverts p, preserving both priors.
            mass = m * n * (1 if i == j else 2)
            alive = full
            for t, row in enumerate(rows, 1):
                alive &= row[v[t - 1]]
                if not alive:
                    break
                s[t] += mass * alive.bit_count()
    return s


def means(s, p, q):
    def phase(x):
        return (3*x*x + 4*x*(1-x))/(1-x*x), (1-x)/(1+x)
    a, k = phase(p)
    b, l = phase(q)
    elapsed = F(sum(s[:-1]), s[0])
    restart = F(s[-1], s[0])
    r = (a + k*(F(43, 18) + (b + l*elapsed)/2))/(1 - k*l*restart/2)
    d = b + l*(elapsed + restart*r)
    assert r == 3*p*p + p*p*r + 4*p*(1-p) + (1-p)**2*(F(43, 18) + d/2)
    assert d == 3*q*q + q*q*d + 4*q*(1-q) + (1-q)**2*(elapsed + restart*r)
    return r, 1 + 3*r/4


def check_suffixes(h):
    """Minimize S_h over every assignment of a suffix of length h-3 to each tour."""
    suffix = ["".join(t) for t in product(LETTERS, repeat=h-3)]
    groups = [[t + s for s in suffix] for t in TOURS]
    # Direct enumeration, independent of the bit masks above.
    pair = {u: {v: sum(all(a != p[int(b)] for a, b in zip(u, v))
                        for p in DERANGEMENTS)
                for earlier in groups[:i] for v in earlier}
            for i, group in enumerate(groups) for u in group}
    # The six diagonal pairs contribute 54. All unordered pairs contribute twice.
    # Discard a partial assignment only when its cost already reaches the best.
    best = 9 * 36 + 1
    def visit(chosen, score):
        nonlocal best
        if len(chosen) == 6:
            best = score
            return
        for u in groups[len(chosen)]:
            cost = score + 2*sum(pair[u][v] for v in chosen)
            if cost < best:
                visit(chosen + (u,), cost)
    visit((), 54)
    return best


def report(name, s, p, q):
    r, m = means(s, p, q)
    print(name, 'survivors', s)
    print('elapsed numerator', sum(s[:-1]), 'terminal numerator', s[-1])
    with localcontext() as ctx:
        ctx.prec = 24
        for symbol, value in [('R', r), ('M', m), ('Du upper bound minus M', DU-m)]:
            print(symbol, value, '=', Decimal(value.numerator)/value.denominator)
    return m


if __name__ == "__main__":
    assert (len(DISTINCT), len(DERANGEMENTS)) == (18, 9)
    assert counts({"123": 1}, DISTINCT) == [18, 14, 11, 9]
    for prior in (DISTINCT, DERANGEMENTS):
        for tour in TOURS:
            assert sorted(p.index('0') for p in prior) == [i for i in (1, 2, 3)
                                                            for _ in range(len(prior)//3)]
            assert sum(tour.index(str(p.index('0'))) + 1 for p in prior) == 2*len(prior)
    small = counts(SHORT, DERANGEMENTS)
    assert small == [324, 252, 198, 162, 114, 74]
    assert check_suffixes(4) == small[4] and check_suffixes(5) == small[5]
    print('Both restricted minima checked.')
    m0 = report('Six words', small, F(8, 25), F(8, 25))
    assert m0 == F(82837381, 23265724) < DU
    with Path(__file__).with_name('strategy.csv').open(newline='') as f:
        rows = list(csv.DictReader(f))
    big = {row['word']: int(row['weight']) for row in rows}
    assert len(rows) == len(big) == 1850 and sum(big.values()) == 10**8
    assert all(len(w) == 18 and w[:3] in TOURS for w in big)
    large = counts(big, DERANGEMENTS)
    m1 = report('Long strategy', large, F(31961, 100000), F(31266, 100000))
    assert m1 < F('3.556928391') < m0
