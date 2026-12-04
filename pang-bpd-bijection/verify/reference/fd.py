"""FD(z) for all fpf involutions z in S_n, by enumerating subsets of strictly-lower staircase cells.
A subset D is in FD(z) iff its reading word (rows top to bottom, right to left; cell (i,j) -> s_{i+j-1}) is an
fpf-involution word: starting from 1fpf = 2143..., each letter conjugates (y -> s y s) and raises length by 2."""
from itertools import combinations
from collections import defaultdict

def length(w): return sum(1 for i in range(len(w)) for j in range(i+1, len(w)) if w[i] > w[j])

def conj(y, a):  # s_a y s_a, y as tuple of values
    def s(t): return a+1 if t == a else a if t == a+1 else t
    v = list(y)
    v[a-1], v[a] = v[a], v[a-1]
    return tuple(s(t) for t in v)

def all_FD(n, order='reading'):
    cells = [(i, j) for i in range(1, n+1) for j in range(1, i) if i + j <= n]
    cells.sort(key=lambda c: (c[0], -c[1]))
    one = tuple(i+2 if i % 2 == 0 else i for i in range(n))  # 2,1,4,3,...
    out = defaultdict(set)
    def rec(k, y, D):
        out[y].add(frozenset(D))
        for m in range(k, len(cells)):
            i, j = cells[m]
            a = i + j - 1
            y2 = conj(y, a)
            if length(y2) == length(y) + 2:
                D.append(cells[m]); rec(m+1, y2, D); D.pop()
    rec(0, one, [])
    return out
