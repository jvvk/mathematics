"""Check two walker models.
(A) k vicious random-turns walkers on Z (strictly increasing positions, one walker moves +-1 per step),
    closed walks of length 2n from (0,1,...,k-1): should equal C(2n,n) u_k(n).
(B) m walkers at positions 1/2 < 3/2 < ... (doubled: 1,3,5,..) with a folding wall at 0 (a step from 1/2 to -1/2
    is reflected back to 1/2, i.e. a loop), strictly increasing, closed walks of length r: should equal y_{2m}(r)."""
from functools import lru_cache
from math import comb
from model import u, y

def closed_A(k, L):
    start = tuple(range(k))
    @lru_cache(None)
    def f(pos, steps):
        if steps == 0: return 1 if pos == start else 0
        tot = 0
        for i in range(k):
            for d in (1, -1):
                p = list(pos); p[i] += d
                if all(p[j] < p[j+1] for j in range(k-1)): tot += f(tuple(p), steps - 1)
        return tot
    return f(start, L)

def closed_B(m, L):
    start = tuple(2*i + 1 for i in range(m))   # doubled half-integers 1,3,5,...
    @lru_cache(None)
    def f(pos, steps):
        if steps == 0: return 1 if pos == start else 0
        tot = 0
        for i in range(m):
            for d in (2, -2):
                p = list(pos); p[i] += d
                if p[i] < 0: p[i] = -p[i]          # fold at the wall
                if all(p[j] < p[j+1] for j in range(m-1)): tot += f(tuple(p), steps - 1)
        return tot
    return f(start, L)

if __name__ == '__main__':
    for k in (2, 4):
        a, b = [closed_A(k, 2*n) for n in range(1, 6)], [comb(2*n, n)*u(n, k) for n in range(1, 6)]
        print('A', k, a, b); assert a == b, k
    for m in (1, 2, 3):
        a, b = [closed_B(m, r) for r in range(1, 9)], [y(r, 2*m) for r in range(1, 9)]
        print('B', m, a, b); assert a == b, m
