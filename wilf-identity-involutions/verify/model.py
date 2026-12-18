"""Wilf's identity in the lattice-word model.
y_k(r) = lattice words of length r on [k];  u_k(n) = pairs of lattice words of length n with equal content.
RHS objects: words on 2k letters (i, bar) with both subwords lattice; sign (-1)^#unbarred."""
import sys
from itertools import product
from math import comb
from functools import lru_cache

def lattice_words(r, k):
    out = []
    def rec(w, c):
        if len(w) == r: out.append(tuple(w)); return
        for i in range(k):
            if i == 0 or c[i] < c[i-1]:
                c[i] += 1; w.append(i); rec(w, c); w.pop(); c[i] -= 1
    rec([], [0]*k); return out

def content(w, k):
    c = [0]*k
    for x in w: c[x] += 1
    return tuple(c)

def u(n, k):
    from collections import Counter
    C = Counter(content(w, k) for w in lattice_words(n, k))
    return sum(v*v for v in C.values())

def y(r, k): return len(lattice_words(r, k))

if __name__ == '__main__':
    for k in (2, 4, 6):
        for n in range(1, 7):
            L = comb(2*n, n) * u(n, k)
            R = sum((-1)**r * comb(2*n, r) * y(r, k) * y(2*n-r, k) for r in range(2*n+1))
            print(k, n, L, R, 'OK' if L == R else 'FAIL')
            assert L == R, (k, n)
    for k in (1, 3):
        n = 3
        L = comb(2*n, n) * u(n, k)
        R = sum((-1)**r * comb(2*n, r) * y(r, k) * y(2*n-r, k) for r in range(2*n+1))
        print('odd', k, n, L, R)
