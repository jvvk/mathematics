"""Checks for "The largest cyclic critical group on a star".

1. Every arithmetical structure on S_n, n = 4, 5, 6 (all solutions of 1/d_1 + ... + 1/d_n = d_0, entries equal to 1 included):
   the largest cyclic critical group has order a_(n-1). For n = 4, 5 the group is computed from the matrix diag(d) - A by a
   Smith normal form, so the theorem of Archer et al. is tested as well; for n = 6 it is taken from that theorem.
2. The finite cases n = 4, 5, 6 of Proposition 7 and the numerical inequalities of the proof.
Usage: python3 -I check.py [NMAX]   (default 6; exits nonzero on failure)
"""
import sys
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm, prod

a = [0, 1]
while len(a) < 14:
    a.append(a[-1] ** 2 + a[-1])


def solutions(n: int, d0: int):
    def rec(num, den, k, lo, d):
        if k == 1:
            if den % num == 0 and den // num >= lo:
                yield d + (den // num,)
            return
        x = max(lo, -(-den // num))
        while x * num <= k * den:
            nn, dd = num * x - den, den * x
            if nn > 0:
                g = gcd(nn, dd)
                yield from rec(nn // g, dd // g, k - 1, x, d + (x,))
            x += 1
    yield from rec(d0, 1, n, 1, ())


def smith(m: list[list[int]]) -> list[int]:
    m, out = [r[:] for r in m], []
    while m and any(any(r) for r in m):
        while True:
            _, i, j = min((abs(v), i, j) for i, r in enumerate(m) for j, v in enumerate(r) if v)
            p = m[i][j]
            for k in range(len(m)):
                if k != i:
                    q = m[k][j] // p
                    m[k] = [x - q * y for x, y in zip(m[k], m[i])]
            for c in range(len(m[0])):
                if c != j:
                    q = m[i][c] // p
                    for r in m:
                        r[c] -= q * r[j]
            if any(m[k][j] for k in range(len(m)) if k != i) or any(m[i][c] for c in range(len(m[0])) if c != j):
                continue
            bad = next((k for k in range(len(m)) if k != i and any(v % p for v in m[k])), None)
            if bad is None:
                break
            m[i] = [x + y for x, y in zip(m[i], m[bad])]
        out.append(abs(p))
        m = [[v for c, v in enumerate(r) if c != j] for k, r in enumerate(m) if k != i]
    return out


def group_from_matrix(d: tuple[int, ...], d0: int) -> tuple[int, bool]:
    n = len(d)
    m = [[d[i] if i == j else 0 for j in range(n)] + [-1] for i in range(n)] + [[-1] * n + [d0]]
    s = smith(m)
    assert len(s) == n
    return prod(s), sum(x > 1 for x in s) <= 1


def group_from_theorem(d: tuple[int, ...]) -> tuple[int, bool]:
    order, rest = divmod(prod(d), lcm(*d) ** 2)
    assert rest == 0
    pairs = {gcd(x, y) for x, y in combinations(d, 2)} - {1}
    cyclic = not pairs or all(gcd(*q) == 1 for q in combinations(d, 4))
    return order, cyclic


def structures(nmax: int) -> None:
    for n in range(4, nmax + 1):
        count, best, bestk = 0, (0, None), (0, None)
        for d0 in range(1, n + 1):
            for d in solutions(n, d0):
                count += 1
                order, cyclic = group_from_theorem(d)
                if n <= 5:
                    assert (order, cyclic) == group_from_matrix(d, d0), d
                if cyclic:
                    best = max(best, (order, d))
                    if d0 == 1:
                        bestk = max(bestk, (order, d))
        assert best[0] == bestk[0] == a[n - 1]
        print(f"n={n}: {count} structures, largest cyclic group {best[0]} = a_{n - 1}, for example d = {best[1]}")


def proposition7() -> None:
    for n in (4, 5, 6):
        best = 0

        def rec(d):
            nonlocal best
            r = 1 - sum(F(1, x) for x in d)
            if r <= 0:
                return
            left = n - len(d)
            top = int(left / r)
            if len(d) == n - 3:
                if not d or top >= d[-1]:
                    best = max(best, prod(d) * top)
                return
            for x in range(d[-1] if d else 2, top + 1):
                rec(d + [x])
        rec([])
        assert best <= 3 * a[n - 1] + 2
        print(f"n={n}: product of the first {n - 2} entries at most {best} <= {3 * a[n - 1] + 2}")


def inequalities() -> None:
    C = lambda m: prod((m + 3 - l) * 2 ** (l - 1) for l in range(1, m + 1))
    for j in range(5):
        m = 5 - j
        assert C(m) * a[j + 1] ** (m + 1) <= 3 * a[6]
    assert [C(m) for m in range(1, 6)] == [3, 24, 480, 23040, 2580480]
    assert all((k + 3) * 2 ** k <= a[k] for k in range(5, 12))
    y, z = [F(1, 3), F(1, 3), F(3, 10)], [F(1, 2), F(1, 5), F(1, 5), F(5, 51)]
    assert 1 - sum(y) == prod(y) == F(1, 30) and 1 - sum(z) == prod(z) == F(1, 510)
    A = 30
    for j in range(3, 12):
        assert j < 5 or 2 * A <= a[j + 1]
        A = A * A + A
    B = 510
    for j in range(4, 12):
        assert 3 * B <= a[j + 1]
        B = B * B + B
    assert 1 - F(1, 3) - F(1, 5) - F(1, 7) - F(1, 9) == F(67, 315) > F(2, 15)
    print("inequalities: ok")


if __name__ == "__main__":
    structures(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
    proposition7()
    inequalities()
    print("OK")
