"""Check the constructions behind the exact extremes for {1..n}, for n = 1..N.

MIN: explicit sequences (Hopkins pairs for odd n; pairs about 2k+1 for n = 4k+2; interleaved pairs for n = 4k).
MAX: stabilise the chip-firing pile (n chips at one site, or n/2 + n/2 on two neighbouring sites) by legal firings,
     check the final configuration is the interval {1..n} and the odometer equals the closed form, then replay the
     firings backwards as averaging moves (a, a+2) -> (a+1, a+1) on {1..n} and check every move is legal.
Every check asserts; exit status 0 means all passed.  Usage: python3 -I verify_constructions.py N
"""
import sys
from collections import Counter


def is_terminal(c: Counter) -> bool:
    vals = [v for v in c if c[v] > 0]
    return len({v % 2 for v in vals}) == len(vals)  # at most one value per parity


def apply(c: Counter, a: int, b: int) -> None:
    assert a != b and (a - b) % 2 == 0 and c[a] > 0 and c[b] > 0, (a, b, dict(c))
    c[a] -= 1
    c[b] -= 1
    c[(a + b) // 2] += 2


def min_sequence(n: int):
    if n % 2:
        return [(a, n + 1 - a) for a in range(1, (n + 1) // 2)]
    k = n // 4
    if n % 4 == 2:
        return [(a, 4 * k + 2 - a) for a in range(1, 2 * k + 1)]
    seq = []
    for i in range(k):
        seq.append((2 * k - 2 * i, 2 * k + 2 + 2 * i))
        seq.append((2 * k - 1 - 2 * i, 2 * k + 1 + 2 * i))
    return seq


def min_formula(n: int) -> int:
    return (n - 1) // 2 if n % 2 else 2 * (n // 4)


def max_formula(n: int) -> int:
    return (n**3 - n) // 24 if n % 2 else (n**3 - 4 * n) // 24


def stabilise(n: int):
    """Legal chip-firing from the pile; returns firing sites in order and the odometer."""
    c = Counter()
    if n % 2:
        c[(n + 1) // 2] = n
    else:
        c[n // 2] = n // 2
        c[n // 2 + 1] = n // 2
    fires, odo = [], Counter()
    stack = [x for x in c if c[x] >= 2]
    while stack:
        x = stack.pop()
        while c[x] >= 2:
            c[x] -= 2
            c[x - 1] += 1
            c[x + 1] += 1
            fires.append(x)
            odo[x] += 1
            for y in (x - 1, x + 1):
                if c[y] >= 2:
                    stack.append(y)
    return c, fires, odo


def odometer_formula(n: int, x: int) -> int:
    if n % 2:
        c = (n + 1) // 2
        d = abs(x - c)
        m = (n - 1) // 2
        return (m - d) * (m - d + 1) // 2 if d <= m else 0
    m = n // 2
    d = x - m if x > m else m + 1 - x  # distance index: 1 at the two pile sites
    return (m - d) * (m - d + 1) // 2 if d <= m else 0


# Self-test of the stopping rule: two distinct values of the same parity still allow a move.
assert not is_terminal(Counter({2: 1, 4: 1})) and not is_terminal(Counter({1: 2, 5: 1, 2: 1}))
assert is_terminal(Counter({2: 3, 3: 1})) and is_terminal(Counter({7: 5}))

N = int(sys.argv[1])
for n in range(1, N + 1):
    # minimum
    c = Counter(range(1, n + 1))
    seq = min_sequence(n)
    for a, b in seq:
        apply(c, a, b)
    assert is_terminal(c) and len(seq) == min_formula(n), n
    # maximum
    fin, fires, odo = stabilise(n)
    assert {x for x in fin if fin[x]} == set(range(1, n + 1)) and all(fin[x] <= 1 for x in fin), n
    assert all(odo[x] == odometer_formula(n, x) for x in set(odo) | set(range(-2, n + 3))), n
    assert len(fires) == max_formula(n), (n, len(fires), max_formula(n))
    c = Counter(range(1, n + 1))
    for x in reversed(fires):
        apply(c, x - 1, x + 1)
    assert is_terminal(c), n
    assert sorted(c.elements()) == sorted([(n + 1) // 2] * n if n % 2 else [n // 2] * (n // 2) + [n // 2 + 1] * (n // 2)), n
print(f"OK: min and max constructions verified for n = 1..{N}")
