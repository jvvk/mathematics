"""Run python3 -B extra_checks.py. No finite checks are used as proof."""
from collections import Counter
from math import log2, floor
import numpy as np
from check import run, lex

def square(M,d):
    S = np.flatnonzero(~M[:,:d].any(axis=1))
    for i in range(d):
        if not M[~M[:,:i+1].any(axis=1),i+1:d].any(axis=0).all():
            return None
    N = M.shape[1]-d
    F = M[S,d:]
    if not F.any(axis=0).all() or np.unique(F,axis=1).shape[1]!=N:
        return None
    (T,_,_),full = run(M)
    (t,_,_),sub = run(F)
    assert t<=T<=t+1
    for step in range(1,T+1):
        r,c = full[step]
        u,v = sub[min(t,step)]
        assert np.array_equal(r[:len(S)],S[u])
        assert np.array_equal(c[:d],np.arange(d))
        assert np.array_equal(c[d:],v+d)
    return T-t

def detect(M):
    # Try arbitrary orders with the desired discrepancy. Construct witnesses
    # directly for each one and independently compare the sorted lists.
    m,N = M.shape
    q,p,w = floor(log2(N)/2),floor(5*log2(N)/4),floor(N**.75)
    results = Counter()
    for i in range(q+1,p+1):
        u = rng.permutation(m)
        v = u.copy()
        j = rng.integers(i,m)
        v[j],v[i-1] = v[i-1],v[j]
        v[i:] = rng.permutation(v[i:])
        x,y = u[i-1],v[i-1]
        zero = np.flatnonzero(~M[u[:q]].any(axis=0))
        first,second = set(),set()
        for col in zero:
            if M[x,col]!=M[y,col]:
                (first if M[x,col]==0 else second).add(bytes(M[u[q:i-1],col]))
        pair = bool(first & second) and len(zero)<=w
        changed = not np.array_equal(lex(M[u].T)[:w],lex(M[v].T)[:w])
        assert changed or not pair
        results[(pair,changed)] += 1
    return results

rng=np.random.default_rng(513972)
for n,d in [(64,2),(256,3),(1024,5)]:
    counts=Counter(square(rng.integers(2,size=(n,n),dtype=np.uint8),d) for _ in range(100))
    print(n,d,'T difference (None for unmet hypotheses)',dict(counts))
counts=Counter()
for _ in range(50):
    counts.update(detect(rng.integers(2,size=(64,4096),dtype=np.uint8)))
print('(witness in prefix, order changed)',dict(counts))
