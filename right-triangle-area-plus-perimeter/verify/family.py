"""Check of Proposition 1 and Theorem 2 (the polynomial family), in exact integer arithmetic.

R(A) is computed directly from the divisor criterion of Section 2: each triangle with value A has inradius r with
t = r + 2 dividing A, s = A/t, and D = s^2 - 6sr + r^2 = (a - b)^2 a square with legs (s + r +- sqrt D)/2 positive
integers. This shares no code with census.c or recheck.py.
"""
from math import isqrt

from sympy import Poly, divisors, expand, symbols


def R(A: int) -> list[tuple[int, int, int]]:
    out = []
    for t in divisors(A):
        r, s = t - 2, A // t
        if r < 1:
            continue
        D = s * s - 6 * s * r + r * r
        if D < 0:
            continue
        w = isqrt(D)
        if w * w != D or (s + r + w) % 2:
            continue
        a, b = (s + r - w) // 2, (s + r + w) // 2
        c = s - r
        if a > 0 and c > 0 and a * a + b * b == c * c and a * b // 2 + a + b + c == A:
            out.append((a, b, c))
    return out


def A_of(k: int) -> int:
    N, C = 6 * k * k, 6 * k
    p = (N + C) * (N - 3) + 2
    return (N + C) * (N - 1) * (N - 2) * p


def main() -> None:
    C, d = symbols("C d")
    N = C * d
    p = (N + C) * (N - 3) + 2
    assert expand(p * C * (p * d + 2) - (N + C) * (N - 1) * (N - 2) * p) == 0
    g, m = N + C, N - 2
    assert expand(g * m * (m + 1) * (g * 1 * (m - 1) + 2) - (N + C) * (N - 1) * (N - 2) * p) == 0
    print("Proposition 1 identity OK")
    k = symbols("k")
    Ak = expand(A_of(k))
    assert Poly(Ak, k).all_coeffs()[:4] == [7776, 15552, 0, -15552]
    assert all(c > 0 for c in Poly(expand(7776 * (k + 1) ** 10 - Ak), k).all_coeffs())
    print("A_k < 7776 (k+1)^10: all coefficients positive OK")
    vals = [A_of(i) for i in range(1, 50)]
    assert all(x < y for x, y in zip(vals, vals[1:]))
    assert A_of(1) == 9120
    assert sorted(R(9120)) == [(96, 180, 204), (114, 152, 190)]
    for i in range(1, 6):
        A = A_of(i)
        got = R(A)
        assert len(got) == 2, (i, A, got)
        print(f"k={i}: A_k={A}, R(A_k)=2 exactly: {sorted(got)}")
    for A in (900, 16380, 280):
        assert len(R(A)) == {900: 2, 16380: 3, 280: 1}[A]
    print("FAMILY CHECK PASSED")


if __name__ == "__main__":
    main()
