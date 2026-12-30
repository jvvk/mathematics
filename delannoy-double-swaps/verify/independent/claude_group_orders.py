"""Independent check of the Codex classification for Delannoy Q1304 (shares no code with check.py).

G(m,p) = < (i i+1)(i+p i+p+1) : i in Z/m >. Claim: for 2 <= q <= m/2 (q = min(p mod m, -p mod m)):
  order = 2^(n-1) n!   if m = 2n and q = n;
  order = 60           if m = 6 and q = 2;
  order = m!/2         otherwise.
"""
from math import factorial
from sympy.combinatorics import Permutation, PermutationGroup


def gen(m: int, p: int) -> list[Permutation]:
    out = []
    for i in range(m):
        a, b = i, (i + 1) % m
        c, d = (i + p) % m, (i + p + 1) % m
        out.append(Permutation([[a, b]], size=m) * Permutation([[c, d]], size=m))
    return out


def claim(m: int, q: int) -> int:
    if m % 2 == 0 and q == m // 2:
        n = m // 2
        return 2 ** (n - 1) * factorial(n)
    if m == 6 and q == 2:
        return 60
    return factorial(m) // 2


bad = 0
cases = 0
for m in range(4, 41):
    for q in range(2, m // 2 + 1):
        G = PermutationGroup(gen(m, q))
        o, c = G.order(), claim(m, q)
        cases += 1
        if o != c:
            bad += 1
            print("MISMATCH", m, q, o, c)
        if m == 6 and q == 2:
            print("m=6 q=2 transitive:", G.is_transitive(), "primitive:", G.is_primitive(), "order", o)
print(f"cases {cases}, mismatches {bad}")
raise SystemExit(1 if bad else 0)
