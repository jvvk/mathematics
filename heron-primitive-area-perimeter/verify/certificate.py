"""Certificate for every finite claim in "Primitive Heron triangles with a common perimeter and area".

Python 3.9+, standard library only, exact integer arithmetic.  Run:  python3 certificate.py
Each check names the place in the paper it certifies.  The independent recheck is recheck.py,
which shares no code with this file.
"""

from fractions import Fraction
from math import gcd, isqrt, prod

if not __debug__:
    raise SystemExit(
        "refusing to run under python -O: the checks are assert statements"
    )


def is_prime(q: int) -> bool:
    return q > 1 and all(q % i for i in range(2, isqrt(q) + 1))


def divisors(n: int) -> list[int]:
    ds = [1]
    i = 2
    while i * i <= n:
        powers = [1]
        while n % i == 0:
            n //= i
            powers.append(powers[-1] * i)
        ds = [d * q for d in ds for q in powers]
        i += 1
    if n > 1:
        ds += [d * n for d in ds]
    return sorted(ds)


def primitive(s: int, row: tuple[int, ...]) -> bool:
    return gcd(*(s - x for x in row)) == 1


def all_rows(s: int, N: int) -> list[tuple[int, int, int]]:
    """Every row x <= y <= z with x+y+z = s, xyz = N (Section 2), primitive or not."""
    out = []
    for x in divisors(N):
        if 3 * x > s:
            break
        D = (s - x) ** 2 - 4 * (N // x)
        if D < 0:
            continue
        r = isqrt(D)
        if r * r != D or (s - x - r) % 2:
            continue
        y, z = (s - x - r) // 2, (s - x + r) // 2
        if x <= y:
            assert x + y + z == s and x * y * z == N
            out.append((x, y, z))
    return out


def primitive_rows(s: int, N: int) -> list[tuple[int, int, int]]:
    return [r for r in all_rows(s, N) if primitive(s, r)]


# ---------------------------------------------------------------- Section 3
def tvbw(m: int, n: int) -> tuple[int, int, int, int]:
    t, v, w = m * m - n * n, n * (2 * m + n), m * m + m * n + n * n
    return t, v, t + v, w


def family_rows(m: int, n: int, j: int) -> tuple[int, int, list[tuple[int, int, int]]]:
    """(s, N, integral rows R_1, R_2, R_3 of Proposition 1, sorted)."""
    t, v, b, w = tvbw(m, n)
    s, N = j * w * w, j**3 * (t * v * b // 2) ** 2
    twice = [
        (2 * v * v, t * b, t * b),
        (2 * t * t, v * b, v * b),
        (2 * t * v, m * m * (m - n) * (2 * m + n), n * (m + n) * (m + 2 * n) ** 2),
    ]
    rows = []
    for R in twice:
        if all(j * x % 2 == 0 for x in R):
            rows.append(tuple(sorted(j * x // 2 for x in R)))
    return s, N, rows


def check_section3() -> None:
    # Proposition 1 identities.  Each is homogeneous in (m, n); a polynomial identity of degree <= 12
    # in one variable holds if it holds at 13 points, so we check n = 1 and m = 0..20 (and n = 3).
    for n in (1, 3):
        for m in range(21):
            t, v, b, w = tvbw(m, n)
            assert b == m * (m + 2 * n)
            assert t * t + t * v + v * v == w * w
            assert v * v + t * b == w * w == t * t + v * b
            R3 = (
                2 * t * v,
                m * m * (m - n) * (2 * m + n),
                n * (m + n) * (m + 2 * n) ** 2,
            )
            assert sum(R3) == 2 * w * w
            assert (
                m * m * (m - n) * (2 * m + n) * n * (m + n) * (m + 2 * n) ** 2
                == t * v * b * b
            )
            assert {R3[1], R3[2]} == {
                t * t + v * v + (t - v) * w,
                t * t + v * v - (t - v) * w,
            }
            assert (m - n) * (m + n) * n * (2 * m + n) * m * (m + 2 * n) == t * v * b
    # Proposition 1 on a grid: integrality, primitivity, distinctness, and gcd(w, tvb) = 1.
    for m in range(2, 60):
        for n in range(1, m, 2):
            if gcd(m, n) != 1 or (m - n) % 3 == 0:
                continue
            t, v, b, w = tvbw(m, n)
            assert gcd(t, v) == 1 and gcd(w, t * v * b) == 1 and t * v * b % 2 == 0
            assert (b % 8 == 0) if m % 2 == 0 else (t % 8 == 0)
            for j in (1, 2):
                s, N, rows = family_rows(m, n, j)
                assert all(sum(r) == s and prod(r) == N and min(r) > 0 for r in rows)
                assert len(set(rows)) == len(rows)
                if j == 1:
                    assert len(rows) == (3 if m % 2 == 0 else 2)
                    assert all(primitive(s, r) for r in rows)
                elif m % 2:
                    R2 = tuple(sorted((2 * t * t, v * b, v * b)))
                    assert R2 in rows and primitive(s, R2)
    # The example (m, n) = (2, 1).
    assert tvbw(2, 1) == (3, 5, 8, 7)
    s, N, rows = family_rows(2, 1, 1)
    assert s == 49 and sorted(rows) == sorted([(12, 12, 25), (9, 20, 20), (10, 15, 24)])
    tri = sorted(tuple(sorted(s - x for x in r)) for r in rows)
    assert tri == sorted([(24, 37, 37), (29, 29, 40), (25, 34, 39)])
    assert isqrt(s * N) ** 2 == s * N and isqrt(s * N) == 420 == 7 * 3 * 5 * 8 // 2
    assert primitive_rows(49, N) == sorted(rows)
    # 98 is the least perimeter at which three primitive Heron triangles share an area.
    for s in range(2, 49):
        areas: dict[int, int] = {}
        for x in range(1, s // 3 + 1):
            for y in range(x, (s - x) // 2 + 1):
                z = s - x - y
                A2 = s * x * y * z
                A = isqrt(A2)
                if A * A == A2 and primitive(s, (x, y, z)):
                    areas[A] = areas.get(A, 0) + 1
        assert max(areas.values(), default=0) <= 2, s
    print(
        "Section 3: Proposition 1 identities, grid 2 <= m < 60, example (2,1), least perimeter 98: OK"
    )


def quartic(m: int, n: int) -> int:
    return (m * m - 8 * m * n - 5 * n * n) * (4 * m * m - 2 * m * n - 5 * n * n)


def check_remark1() -> None:
    for m in range(13):  # homogeneous of degree 8 in (m, n): 9 points suffice
        t, v, b, w = tvbw(m, 1)
        assert 4 * (w * w - 4 * t * v) ** 2 - t * v * b * b == (
            m * m - 2 * m - 2
        ) ** 2 * quartic(m, 1)
    X = Fraction(4, 3)
    assert (X * X - 8 * X - 5) * (4 * X * X - 2 * X - 5) == Fraction(25, 9) ** 2
    m, n = 4, 3
    s, N, rows = family_rows(m, n, 1)
    t, v, b, w = tvbw(m, n)
    assert s == 1369 and 4 * t * v == 924
    assert isqrt(s * N) == 170940 and tuple(sorted(s - x for x in (60, 385, 924))) == (445, 984, 1309)
    fourth = (60, 385, 924)
    assert sum(fourth) == s and prod(fourth) == N and primitive(s, fourth)
    assert fourth not in rows and len(rows) == 3
    assert sorted(rows + [fourth]) == primitive_rows(s, N)
    print(
        "Remark 1: degree-8 identity, point (4/3, 25/9), fourth row (924, 60, 385) at s = 1369: OK"
    )


# ---------------------------------------------------------------- Section 4
def forms(m: int, n: int) -> tuple[int, int, int, int]:
    return m + 19 * n, 5 * m + 18 * n, 50 * n - 3 * m, 19 * m - 60 * n


def five(m: int, n: int) -> tuple[int, int, list[tuple[int, int, int]]]:
    a, b, c, d = forms(m, n)
    S, N = 703703 * m * n, 117100714500 * m * n * a * b * c * d
    rows = [
        (13167 * m * a, 38500 * n * b, 231 * c * d),
        (1386 * m * b, 36575 * n * d, 2310 * a * c),
        (3850 * m * c, 13167 * n * d, 2310 * a * b),
        (456533 * m * n, 450 * a * d, 570 * b * c),
        (69300 * m * n, 1155 * a * d, 1463 * b * c),
    ]
    return S, N, rows


def side_gcds(m: int, n: int) -> list[int]:
    S, _, rows = five(m, n)
    return [gcd(*(S - x for x in r)) for r in rows]


M0 = 55129906250269197309115
N0 = 3552340753025002787691
W0 = 1750729549625150227918999841558425242540553711950
P0 = 238637827161665011563091542896568300869901542218


def check_section4() -> None:
    # Lemma 2: sums have degree 2, products degree 6 in (m, n); check n = 1, m = 0..12.
    for m in range(13):
        S, N, rows = five(m, 1)
        assert all(sum(r) == S and prod(r) == N for r in rows)
        a, b, c, d = forms(m, 1)
        assert S * N == (3379530 * m) ** 2 * 7215 * a * b * c * d
    S, N, rows = five(1, 0)
    assert (
        13167 * 1 + 231 * (-3) * 19 == 0
    )  # the m^2 coefficient of the first sum, as in the proof
    assert 703703 * 117100714500 == 3379530**2 * 7215
    assert (
        13167 * 38500 * 231
        == 1386 * 36575 * 2310
        == 3850 * 13167 * 2310
        == 456533 * 450 * 570
        == 69300 * 1155 * 1463
        == 117100714500
    )
    # Positivity on 60/19 < m/n < 50/3: every entry is a product of positive factors there.
    for m, n in [(61, 19), (16, 1), (49, 3), (7, 2), (1000, 61)]:
        assert Fraction(60, 19) < Fraction(m, n) < Fraction(50, 3)
        assert all(min(r) > 0 for r in five(m, n)[2]) and min(forms(m, n)) > 0
    # Four distinct roots of f.
    assert (
        len({Fraction(-19), Fraction(-18, 5), Fraction(50, 3), Fraction(60, 19)}) == 4
    )
    # The seed.
    m, n, w = M0, N0, W0
    assert gcd(m, n) == 1 and Fraction(60, 19) < Fraction(m, n) < Fraction(50, 3)
    assert w * w == 7215 * prod(forms(m, n))
    G = side_gcds(m, n)
    assert G == [1155] * 5
    assert side_gcds(1, 0) == [13167, 6930, 11550, 8550, 21945]
    assert side_gcds(0, 1) == [693000, 2194500, 790020, 513000, 1316700]
    S, N, rows = five(m, n)
    assert len({tuple(sorted(r)) for r in rows}) == 5
    g = 1155
    assert S % g == 0 and 2 * S // g == P0
    s = S // g
    area_num = 3379530 * m * n * w
    assert area_num % (g * g) == 0
    area = area_num // (g * g)
    tris = set()
    for r in rows:
        assert min(r) > 0 and all(x % g == 0 for x in r)
        a, b, c = sorted((S - x) // g for x in r)
        assert 0 < a <= b <= c < a + b and gcd(a, b, c) == 1 and a + b + c == 2 * s
        assert s * (s - a) * (s - b) * (s - c) == area * area
        tris.add((a, b, c))
    assert len(tris) == 5
    # Lemma 3: reduction at 31 and 71.
    lead = 7215 * 5 * (-3) * 19
    for p, roots in [(31, [12, 15, 26, 27]), (71, [39, 48, 52, 64])]:
        assert is_prime(p) and lead % p != 0
        assert [T for T in range(p) if 7215 * prod(forms(T, 1)) % p == 0] == roots
        assert n % p != 0 and (m - (-19) * n) % p == 0 and w % p == 0
        assert (-19) % p in roots
    print(
        "Section 4: Lemma 2, seed, gcd table, five primitive triangles, P0, area, reductions at 31, 71: OK"
    )


# ---------------------------------------------------------------- Section 5
def L(m: int, n: int) -> tuple[int, ...]:
    return (m - n, m + n, n, 2 * m + n, m, m + 2 * n)


CERT = [
    (
        34,
        21,
        1,
        (1, 5, 3, 1, 2, 4),
        (13, 11, 7, 89, 17, 19),
        5340721,
        2980957015468832400,
        [
            (511225, 2414748, 2414748),
            (668746, 1336335, 3335640),
            (923780, 923780, 3493161),
        ],
    ),
    (
        33,
        19,
        1,
        (2, 4, 1, 5, 3, 1),
        (7, 13, 19, 17, 11, 71),
        4313929,
        1897109495641760400,
        [(647955, 1175720, 2490254), (852852, 852852, 2608225)],
    ),
    (
        33,
        19,
        2,
        (2, 4, 1, 5, 3, 1),
        (7, 13, 19, 17, 11, 71),
        8627858,
        15176875965134083200,
        [(1059968, 3783945, 3783945)],
    ),
]


def check_section5() -> None:
    M = 30 * 2**70
    for m0, n0, j, c, p, s0, Nn, table in CERT:
        t, v, b, w = tvbw(m0, n0)
        assert prod(L(m0, n0)) == t * v * b
        assert L(m0, n0) == tuple(ci * pi for ci, pi in zip(c, p))
        assert (
            len(set(p)) == 6
            and all(is_prime(q) and q > 5 for q in p)
            and prod(c) == 120
        )
        assert all(120 % ci == 0 for ci in c)
        assert n0 % 2 == 1 and (m0 - n0) % 3 != 0 and gcd(m0, n0) == 1
        assert {c[0] * c[1], c[2] * c[3]} in ({5, 3}, {8, 5})
        s, N, rows = family_rows(m0, n0, j)
        assert (s, N) == (s0, Nn) and N == 3600 * j**3 * prod(q * q for q in p)
        assert M > 3 * N and M > s and M % 120 == 0
        got = primitive_rows(s, N)
        assert (
            got == table and len(got) == {(34, 1): 3, (33, 1): 2, (33, 2): 1}[(m0, j)]
        )
        assert sorted(rows if j == 1 else [r for r in rows if primitive(s, r)]) == table
    # Each L_i has a coefficient +-1, and the six forms are pairwise non-proportional.
    coeffs = [(1, -1), (1, 1), (0, 1), (2, 1), (1, 0), (1, 2)]
    assert all(1 in map(abs, cf) for cf in coeffs)
    assert all(
        a1 * b2 != a2 * b1
        for i, (a1, b1) in enumerate(coeffs)
        for (a2, b2) in coeffs[i + 1 :]
    )
    assert all(x > 0 for x in L(2, 1))
    print(
        "Section 5: three certificates (counts 3, 2, 1), M = 30*2^70 bounds, form hypotheses: OK"
    )


# ---------------------------------------------------------------- Section 6
def check_section6() -> None:
    # The model (1): for random rationals x, y, z the point (X, Y) lies on E_c with c = xyz/s^3.
    import random

    rng = random.Random(1)
    for _ in range(200):
        x, y, z = (Fraction(rng.randint(1, 99), rng.randint(1, 9)) for _ in range(3))
        s = x + y + z
        c = x * y * z / s**3
        e = x * y + y * z + z * x
        X, Y = -4 * e / s**2, 4 * (x - y) * (y - z) * (z - x) / s**3
        assert Y * Y == X**3 + X**2 - 72 * c * X - 64 * c - 432 * c * c
        assert -Fraction(4, 3) <= X < 0
    # Discriminant of X^3 + X^2 - 72cX - 64c - 432c^2 is 256 c (1 - 27c)^3: degree 4 in c, check 6 points.
    for c in (Fraction(k, 7) for k in range(1, 7)):
        a1, a2, a3 = Fraction(1), -72 * c, -64 * c - 432 * c * c
        disc = (
            18 * a1 * a2 * a3 - 4 * a1**3 * a3 + a1**2 * a2**2 - 4 * a2**3 - 27 * a3**2
        )
        assert disc == 256 * c * (1 - 27 * c) ** 3
    print(
        "Section 6: curve model (1) on 200 random triples, discriminant 256c(1-27c)^3: OK"
    )


if __name__ == "__main__":
    check_section3()
    check_remark1()
    check_section4()
    check_section5()
    check_section6()
    print("ALL PAPER CLAIMS VERIFIED")
