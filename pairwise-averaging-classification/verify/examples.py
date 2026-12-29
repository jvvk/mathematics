"""Recompute every explicit number in the note (J4). Standard library only."""
from fractions import Fraction as F
from math import gcd
from functools import reduce

def normalise(x):
    x = [F(v) for v in x]
    d = [v - x[0] for v in x]
    den = reduce(lambda a, b: a * b // gcd(a, b), (v.denominator for v in d), 1)
    ints = [int(v * den) for v in d]
    g = reduce(gcd, (abs(v) for v in ints))
    return [v // g for v in ints], F(g, den)

z, delta = normalise([0, 0, 0, 0, 5])
assert (z, delta) == ([0, 0, 0, 0, 1], 5) and sum(z) % 5 != 0
z, delta = normalise([40, 0, 32, 29, 29])
assert z == [0, -40, -8, -11, -11] and sum(z) == -70 and sum(z) % 5 == 0

x = [F(v) for v in (1, 1, 2, 2, 3, 3, -12)]
for a, b in [(7, 1), (2, 3), (4, 5), (6, 7), (1, 2), (3, 4), (5, 1), (2, 6), (7, 3)]:
    x[a - 1] = x[b - 1] = (x[a - 1] + x[b - 1]) / 2
assert [8 * v for v in x] == [2, -13, 3, 16, 2, -13, 3]
# R_12 on pair values (1,2,3), singleton -12: x1 <- x1 + s - x2, s <- 2 x2 - s
assert (1 + (-12) - 2, 2 * 2 - (-12)) == (-13, 16)
assert pow(2, 3, 7) == 1

# five-entry operations A and C, and the six-entry step, replayed move by move on sample values
def avg(l, i, j):
    l[i] = l[j] = (l[i] + l[j]) / 2
for a, b in [(3, 1), (7, -2), (5, 4), (-6, 11)]:
    l = [F(a), F(a), F(b), F(b), F(-2 * a - 2 * b)]
    avg(l, 0, 2); avg(l, 1, 4)              # A
    assert sorted(2 * v for v in l) == sorted([a + b, a + b, -a - 2 * b, -a - 2 * b, 2 * b])
    l = [F(a), F(a), F(b), F(b), F(-2 * a - 2 * b)]
    avg(l, 0, 4); avg(l, 4, 2); avg(l, 0, 1)  # C: a with c -> u,u ; u with b ; u with a
    assert sorted(-4 * v for v in l) == sorted([a, a, 2 * b - a, 2 * b - a, -4 * b])
for a, b in [(1, 2), (2, 5), (4, 7)]:
    c = -a - b
    l = [F(a), F(a), F(b), F(b), F(c), F(c)]
    avg(l, 2, 4); avg(l, 0, 5); avg(l, 5, 3); avg(l, 0, 1)
    assert sorted(4 * v for v in l) == sorted([-2 * a, -2 * a, b, b, 2 * a - b, 2 * a - b])
print("examples.py: all stated numbers and the n = 5, 6 operations recomputed: PASS")
