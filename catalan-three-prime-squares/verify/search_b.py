"""Second search, sharing no code with search_a.py: for odd m, 5 ∤ m, 1 <= m <= M, does 3m^2 = p^2+q^2+r^2 with primes p,q,r > 3?
Method: sieve, then for each m loop over the largest prime r and test p^2+q^2 = rest via a set."""
import sys
from math import isqrt

def sieve(n: int) -> list[int]:
    s = bytearray([1]) * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(5, n + 1) if s[i]]

M = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
P = sieve(2 * M)
sq = [p * p for p in P]
sqset = set(sq)
fails, nondiag = [], 0
for m in range(1, M + 1, 2):
    if m % 5 == 0: continue
    n = 3 * m * m
    found = False
    for r2 in reversed(sq):
        if r2 >= n: continue
        if 3 * r2 < n: break            # r is the largest of the three
        rest = n - r2
        for p2 in sq:
            if 2 * p2 > rest: break
            if rest - p2 in sqset and rest - p2 <= r2:
                found = True; break
        if found: break
    if not found: fails.append(m)
print(f"M={M} failures={fails}")
assert fails == [1, 3], fails
print("OK: the only failures up to", M, "are m = 1, 3")
