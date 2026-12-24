"""Independent recheck (shares no code with census.c).

Enumerates integer right triangles by Euclid parameters (m, n, k): legs k(m^2 - n^2), 2kmn, hypotenuse k(m^2 + n^2),
gcd(m, n) = 1, m - n odd. Value A = area + perimeter. Counts values A <= 10^j attained exactly 1, 2, 3 times and
asserts the rows of Table 1 up to 10^9, the small cases of the introduction, and that no value has R(A) >= 4.
"""
from collections import Counter
from math import gcd, isqrt

X = 10**9
EXPECTED = {10**5: (605, 41, 2), 10**7: (10202, 244, 7), 10**9: (142927, 1030, 19)}


def triangles(limit: int) -> dict[int, list[tuple[int, int, int]]]:
    out: dict[int, list[tuple[int, int, int]]] = {}
    m = 2
    while m * (m + 1) ** 2 <= limit:
        for n in range(1, m):
            if (m - n) % 2 == 0 or gcd(m, n) != 1:
                continue
            a0, b0, c0 = m * m - n * n, 2 * m * n, m * m + n * n
            k = 1
            while True:
                a, b, c = k * a0, k * b0, k * c0
                assert a * a + b * b == c * c
                A = a * b // 2 + a + b + c
                if A > limit:
                    break
                out.setdefault(A, []).append(tuple(sorted((a, b))) + (c,))
                k += 1
        m += 1
    return out


def main() -> None:
    t = triangles(X)
    counts = Counter(len(v) for v in t.values())
    assert max(counts) == 3, counts
    for lim, exp in EXPECTED.items():
        c = Counter(len(v) for A, v in t.items() if A <= lim)
        got = (c[1], c[2], c[3])
        assert got == exp, (lim, got, exp)
        print(f"recheck 1e{len(str(lim)) - 1}: N1, N2, N3 = {got} OK")
    for A, tri in [(280, [(20, 21, 29)]), (270, [(9, 40, 41)]), (100, [(8, 15, 17)]), (90, [(9, 12, 15)])]:
        assert t[A] == tri, (A, t[A])
    assert sorted(t[900]) == [(18, 80, 82), (25, 60, 65)]
    assert sorted(t[16380]) == [(39, 760, 761), (72, 429, 435), (140, 225, 265)]
    assert min(A for A, v in t.items() if len(v) == 2) == 900
    assert min(A for A, v in t.items() if len(v) == 3) == 16380
    print("recheck: small cases (280, 270, 100, 90, 900, 16380) OK")
    print("RECHECK PASSED")


if __name__ == "__main__":
    main()
