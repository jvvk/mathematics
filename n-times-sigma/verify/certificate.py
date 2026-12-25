"""Certificate for 'Primitive solutions of m sigma(m) = n sigma(n)', Section 6.

Counts primitive solutions (x, y), x < y <= N, of A(x) = A(y), A(n) = n*sigma(n): pairs such that no
common divisor d > 1 leaves a solution (x/d, y/d). Checks the counts 38 (N = 10^6) and 46 (N = 1.5*10^6)
and the record pair. Exits nonzero on any mismatch.
Usage: python3 certificate.py
"""
import sys
from math import gcd
from collections import defaultdict

import numpy as np


def sigma_table(n: int) -> np.ndarray:
    s = np.zeros(n + 1, dtype=np.int64)
    for d in range(1, n + 1):
        s[d::d] += d
    return s


def divisors(n: int) -> list[int]:
    out, d = [], 1
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            if d * d != n:
                out.append(n // d)
        d += 1
    return out


def sigma_int(fac: dict[int, int]) -> int:
    r = 1
    for p, e in fac.items():
        r *= (p ** (e + 1) - 1) // (p - 1)
    return r


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primitive_pairs(N: int, s: np.ndarray) -> list[tuple[int, int]]:
    A = lambda n: n * int(s[n])
    groups: dict[int, list[int]] = defaultdict(list)
    for n in range(1, N + 1):
        groups[A(n)].append(n)
    pairs = []
    for vals in groups.values():
        for i in range(len(vals)):
            for j in range(i + 1, len(vals)):
                x, y = vals[i], vals[j]
                g = gcd(x, y)
                if all(A(x // d) != A(y // d) for d in divisors(g) if d > 1):
                    pairs.append((x, y))
    return sorted(pairs, key=lambda t: (t[1], t[0]))


X_FAC = {2: 21, 3: 5, 5: 4, 7: 1, 11: 2, 13: 2, 17: 7, 19: 2, 23: 6, 29: 4, 31: 1, 37: 2, 41: 4, 43: 2,
         47: 2, 53: 3, 61: 3, 79: 2, 97: 1, 113: 1, 131: 1, 157: 1, 349: 1, 523: 1, 547: 1, 1723: 1,
         5581: 1, 7793: 1, 889453: 1, 25646167: 1, 88009573: 1}
Y_FAC = {17: 6, 23: 5, 29: 6, 37: 1, 41: 5, 43: 3, 53: 4, 61: 5, 71: 1, 79: 1, 89: 1, 127: 1, 137: 1,
         229: 1, 281: 1, 431: 1, 433: 1, 631: 1, 683: 1, 1861: 1, 2791: 1, 10847: 1, 13999: 1, 41761: 1,
         579281: 1, 732541: 1, 830279: 1, 5336717: 1}


def check_record() -> list[str]:
    errs = []
    if not all(is_probable_prime(p) for p in list(X_FAC) + list(Y_FAC)):
        errs.append("record: a listed factor is not prime")
    x = y = 1
    for p, e in X_FAC.items():
        x *= p ** e
    for p, e in Y_FAC.items():
        y *= p ** e
    if x * sigma_int(X_FAC) != y * sigma_int(Y_FAC):
        errs.append("record: A(x) != A(y)")
    if not (2362366614037 * x < 1000000000000 * y < 2362366614038 * x):
        errs.append("record: ratio not 2.362366614037...")
    common = {p: min(X_FAC[p], Y_FAC[p]) for p in X_FAC if p in Y_FAC}
    divs = [{}]
    for p, e in common.items():
        divs = [{**d, p: k} if k else dict(d) for d in divs for k in range(e + 1)]
    if len(divs) != 201600:
        errs.append(f"record: {len(divs)} common divisors, expected 201600")
    for d in divs:
        if not d:
            continue
        xf = {p: e - d.get(p, 0) for p, e in X_FAC.items()}
        yf = {p: e - d.get(p, 0) for p, e in Y_FAC.items()}
        xq = yq = 1
        for p, e in xf.items():
            xq *= p ** e
        for p, e in yf.items():
            yq *= p ** e
        if xq * sigma_int(xf) == yq * sigma_int(yf):
            errs.append(f"record: divisor {d} preserves the equation")
            break
    return errs


def main() -> int:
    N = 1_500_000
    s = sigma_table(N)
    pairs = primitive_pairs(N, s)
    n1 = sum(1 for x, y in pairs if y <= 10**6)
    errs = []
    expect1, expect2 = 38, 46
    if n1 != expect1:
        errs.append(f"count to 10^6: {n1}, expected {expect1}")
    if len(pairs) != expect2:
        errs.append(f"count to 1.5*10^6: {len(pairs)}, expected {expect2}")
    ratio = max(y / x for x, y in pairs)
    if (189875, 119700) not in [(y, x) for x, y in pairs] or abs(ratio - 189875 / 119700) > 1e-12:
        errs.append(f"max ratio {ratio}, expected 189875/119700")
    if pairs[0] != (12, 14):
        errs.append("least pair is not (12, 14)")
    errs += check_record()
    print(f"primitive pairs: {n1} with y <= 10^6, {len(pairs)} with y <= 1.5*10^6; max ratio {ratio:.6f}")
    for e in errs:
        print("FAIL:", e)
    print("PASS" if not errs else "FAILED")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
