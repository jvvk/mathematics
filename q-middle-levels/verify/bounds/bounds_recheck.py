"""Independent exact-rational evaluation of the numerical inequalities of Propositions 13 and 15 of note.tex
(Prop. 15 at q = 23 and q = 25, which with the monotonicity stated in the paper covers q >= 25; Prop. 13 at sample k, q).

Written separately from Codex's bounds.py (shares no code). Each assertion names the sentence it checks.
Monotonicity in q (used for q >= 25) is checked on a range of q as well as argued in the text.
Run: python3 -I bounds_recheck.py
"""
from fractions import Fraction as Fr
import math
if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")


def b(q: int, s: Fr) -> Fr:
    return (1 - s) / (1 + (q * q - 1) * s)


def n3(q: int) -> int:
    return q**6 + q**4 + q**3 + q**2 + 1


def D3(q: int) -> int:
    return (q + 1) * (q * q + 1)


def F(q: int, t: int, s: Fr) -> Fr:
    return Fr(71, 1000) - b(q, s) / 2 - Fr(t + 4, D3(q))


def gauss(d: int, k: int, q: int) -> int:
    num = math.prod(q ** (d - i) - 1 for i in range(k))
    den = math.prod(q ** (i + 1) - 1 for i in range(k))
    assert num % den == 0
    return num // den


def prop15(q: int) -> None:
    n, D = n3(q), D3(q)
    assert n == gauss(7, 3, q) * (q - 1) // (q**7 - 1)                 # n = [7 3]_q / [7]
    assert q**6 <= n < Fr(101, 100) * q**6                             # q^6 <= n < 1.01 q^6
    assert D - q - 8 >= q**3                                           # D - q - 8 >= q^3
    s1 = Fr(D - q - 8, n)
    assert s1 >= Fr(99, 100) / q**3                                    # s_1 >= 0.99/q^3
    assert 1 - b(q, s1) >= Fr(99, 100) / (q + Fr(99, 100)) > Fr(94, 100) / q
    assert Fr(2 * D + 9, n) < Fr(5, q**3) < Fr(4, 100) / q              # (2D+9)/n < 5/q^3 < 0.04/q
    s2 = Fr(45, 100) / q                                               # 2 s_2 > 0.90/q
    assert b(q, s2) < Fr(9, 100)
    assert Fr(2 * (q + 5), D) < Fr(5, 1000) and Fr(7, n) < Fr(1, 1000)
    lo = 1 - Fr(9, 100) - Fr(5, 1000) - Fr(1, 1000)
    assert lo / 2 > Fr(44, 100) and (lo - Fr(569, 1000)) / 2 > Fr(12, 100)
    assert 1 - b(q, Fr(44, 100)) > Fr(997, 1000)                       # |P|/n > 0.997
    H = q**4 + q**2 + 1
    assert Fr(q * H, Fr(21, 1000) * q**6) < 3                          # qH/(sn) < 3 for s >= 0.021
    assert 7 * (Fr(142, 1000) * n + 8) < Fr(997, 1000) * n            # seven intervals fit
    assert 4 * (Fr(142, 1000) + Fr(8, n)) < Fr(569, 1000)
    assert Fr(42, 1000) > Fr(1, q + 1)
    # good vertex for all seven / all four: bad counts are each < 0.03 n (strict), reachable > 0.44 / > 0.12
    assert 7 * Fr(3, 100) <= Fr(44, 100) and 4 * Fr(3, 100) <= Fr(12, 100)
    # connectivity: 1 - b_q(s) - s > 5/n on [1/n, 1/2]; concave in s, so the endpoints suffice
    for s in (Fr(1, n), Fr(1, 2)):
        assert 1 - b(q, s) - s > Fr(5, n)


def rounds() -> None:
    # q = 23 thinning schedule.
    q = 23
    assert n3(q) == 148328427
    m = math.ceil(Fr(3, 100) * n3(q))
    for t in range(56):
        th = Fr(3, 4) if t < 30 else Fr(4, 5)
        assert F(q, t, th * Fr(3, 100)) > Fr(3, 100)
        m = math.ceil(th * m)
        if t == 29:
            assert m == 796, m
    assert m == 4, m
    # q >= 25 schedule, for every q in a range, and the q = 25 / ratio argument.
    for q in [25, 27, 29, 31, 32, 37, 41, 49, 64, 81, 101, 128, 243, 256, 1024]:
        m0 = math.ceil(Fr(3, 100) * n3(q))
        assert m0 <= Fr(31, 1000) * q**6
        m = m0
        for t in range(4 * q - 11):
            assert F(q, t, Fr(3, 4) * Fr(3, 100)) > Fr(3, 100)
            m = math.ceil(Fr(3, 4) * m)
        assert m <= 4, (q, m)
        for t in range(4 * q - 11, 4 * q):
            assert F(q, t, Fr(21, 1000)) > Fr(25, 1000)
    assert Fr(3, 4) ** (4 * 25 - 11) * Fr(31, 1000) * 25**6 < 1
    assert Fr(3, 4) ** 4 * Fr(26, 25) ** 6 < 1
    # Final chains, with F at the largest time index used.
    for q, t in ((23, 66), (25, 100)):
        for a, c in ((30, 36), (36, 40), (40, 42), (21, 25), (25, 31), (31, 37), (37, 42)):
            assert F(q, t, Fr(a, 1000)) > Fr(c, 1000), (q, t, a)


def prop13() -> None:
    for k in range(4, 13):
        a, d = k * (k - 1), 2 * k + 1
        r, m = a + 2, 2 * a + 6
        beta = Fr(1, m + 1)
        assert m + 1 <= 2 * k * k
        for q in sorted({16 * k * k + j for j in (0, 1, 7, 100)}):
            # q need not be a prime power here: every inequality is monotone in q.
            N = (q**d - 1) // (q - 1)
            n = Fr(gauss(d, k, q), N)
            assert Fr(q**a, 2) < n < 2 * q**a
            assert q * beta >= 8
            assert (Fr(q * q, 2) - 8) / 3 >= q                         # growth factor q while s <= q^-2
            assert b(q, Fr(1, q * q)) < Fr(1, 2)
            assert (1 - b(q, Fr(1, q * q)) - 8 / n) / 3 > Fr(15, 100)
            assert b(q, Fr(15, 100)) < Fr(1, 100)
            assert (1 - b(q, Fr(15, 100)) - 8 / n) / 3 > Fr(30, 100)
            assert b(q, Fr(3, 10)) < Fr(4, q * q)
            assert m * (beta + 8 / n) < 1 - Fr(4, q * q) - 1 / n       # intervals fit
            assert 7 / (q * q * beta) <= 7 * beta / 64 < beta / 7
            assert m * beta / 7 < Fr(3, 10)
            assert beta / 7 > Fr(1, q + 1)
            assert Fr(q * q - 1, 2 * (n + q * q - 1)) > 6 / n


if __name__ == "__main__":
    for q in [23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 64, 81, 125, 128, 139, 256, 1024]:
        prop15(q)
    rounds()
    prop13()
    print("PASS: the evaluated inequalities of Propositions 13 and 15 hold")
