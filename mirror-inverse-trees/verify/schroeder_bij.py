"""Check the decomposition D = U + U*D + D*D for Stanley's trees (every unary vertex has a leaf child).
Trees: tuple of child subtrees; leaf = (). D = trees with >= 2 vertices; U = pairs ('U', T) with T any tree."""
import sys
if not __debug__:
    raise SystemExit("FAIL: assertions are required; do not run under python -O")
from functools import lru_cache

LEAF = ()

def size(t): return 1 + sum(size(c) for c in t)

@lru_cache(None)
def trees(n):
    if n == 1: return (LEAF,)
    out = []
    if n == 2: out.append((LEAF,))                     # stick
    def seqs(m, minparts):                             # ordered sequences of trees, total m vertices
        if m == 0:
            if minparts <= 0: yield ()
            return
        for a in range(1, m + 1):
            for t in trees(a):
                for rest in seqs(m - a, minparts - 1): yield (t,) + rest
    out += [s for s in seqs(n - 1, 2)]
    return tuple(out)

def phi(T):
    """D-tree -> ('U', S) | ('UD', S, D) | ('DD', D1, D2)."""
    ch = T
    if ch[0] == LEAF:
        rest = ch[1:]
        if len(rest) == 1 and size(rest[0]) >= 2: return ('DD', (LEAF,), rest[0])   # r(., S), S in D
        if len(rest) == 0: return ('U', LEAF)                                     # stick -> (r, .)
        if len(rest) == 1: return ('U', (LEAF,))                                  # cherry -> (r, stick)
        return ('U', rest)                                                        # r(., S1..Sj) -> (r, t(S1..Sj))
    T1 = ch[0]
    if len(ch) == 2: return ('UD', ch[1], T1)                                     # r(T1, T2) -> (U(r,T2), T1)
    return ('DD', ch[1:], T1)                                                     # r(T1, T2..Tk) -> (r(T2..Tk), T1)

N = int(sys.argv[1]) if len(sys.argv) > 1 else 10
for n in range(2, N + 1):
    D = [t for t in trees(n)]
    imgs = [phi(t) for t in D]
    assert len(set(imgs)) == len(imgs), n
    # target set: U of size n, U x D, D x D (as sizes)
    U = lambda m: [('U', t) for t in trees(m - 1)] if m >= 2 else []
    target = set(U(n))
    for a in range(2, n - 1):
        for (_, s) in U(a):
            for d in trees(n - a):
                if size(d) >= 2: target.add(('UD', s, d))
        for d1 in trees(a):
            if size(d1) < 2: continue
            for d2 in trees(n - a):
                if size(d2) >= 2: target.add(('DD', d1, d2))
    assert set(imgs) == target, (n, len(imgs), len(target))
    print(n, len(D), 'bijective PASS', flush=True)
