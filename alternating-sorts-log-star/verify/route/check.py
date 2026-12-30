"""Independent small counts, row locking and random tests of the projection.
Run python3 check.py. These tests are illustrative. No finite search is used
as a premise in the asymptotic proof.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import log2, ceil, floor
import numpy as np


def exhaustive():
    for n in range(1,5):
        counts = Counter()
        for bits in product((0,1),repeat=n*n):
            rows = tuple(bits[i:i+n] for i in range(0,n*n,n))
            r = c = list(range(n))
            for t in range(1,2*n+3):
                if t%2:
                    old = r
                    r = sorted(r,key=lambda i: tuple(rows[i][j] for j in c))
                    k = (t-1)//2
                    assert old[:k]==r[:k]
                    if t>1 and old==r: break
                else:
                    old = c
                    c = sorted(c,key=lambda j: tuple(rows[i][j] for i in r))
                    k = (t-2)//2
                    assert old[:k]==c[:k]
                    if old==c: break
            else:
                raise AssertionError()
            counts[t-1] += 1
        print(n,dict(sorted(counts.items())),Fraction(sum(counts.elements()),counts.total()))


def lex(M):
    words = np.ascontiguousarray(np.packbits(M,axis=1))
    return np.argsort(words.view('V'+str(words.shape[1])).ravel(),kind='stable')


def run(M):
    m,n = M.shape
    r,c = np.arange(m),np.arange(n)
    states = [(r,c)]
    for t in range(1,2*min(m,n)+5):
        if t%2:
            old = r
            r = r[lex(M[r][:,c])]
            k = (t-1)//2
            assert np.array_equal(old[:k],r[:k])
            if t>1 and np.array_equal(r,old): break
        else:
            old = c
            c = c[lex(M[r][:,c].T)]
            k = (t-2)//2
            assert np.array_equal(old[:k],c[:k])
            if np.array_equal(c,old): break
        states.append((r,c))
    else:
        raise AssertionError()
    T = len(states)-1
    U = T if T%2 else T-1
    w = floor(n**.75)
    V = max([0]+[t for t in range(2,T+1,2)
                 if not np.array_equal(states[t][1][:w],states[t-1][1][:w])])
    return (T,U,V),states


def projection(M,states,stats):
    # Test the deterministic projection, even at sizes too small for
    # asymptotic inequalities involving log n. Check its hypotheses directly.
    m,n = M.shape
    h = ceil(3*log2(m))
    r = floor(log2(n))-4
    assert 0<r<m and h<n
    order = states[1][0]
    P = M[order]
    if len(np.unique(P[:,:h],axis=0)) != m: return None
    for i in range(r):
        zero = ~P[:i+1,h:].any(axis=0)
        if not P[i+1:,h:][:,zero].any(axis=1).all(): return None
    J = np.flatnonzero(~P[:r].any(axis=0))
    B = J[J>=h]
    if len(np.unique(P[r:,B],axis=0)) != m-r: return None
    k = int(np.count_nonzero(J<h))
    if not np.array_equal(J[:k],np.arange(k)): return None
    for i in range(k):
        if not P[~P[:,:i+1].any(axis=1),i+1:k].any(axis=0).all(): return None
    A = order[r:np.count_nonzero(~P[:,:k].any(axis=1))]
    if not len(A) or not len(B): return None
    F = M[np.ix_(A,B)].T
    if not F.any(axis=1).all() or len(np.unique(F,axis=0)) != len(B): return None
    child,substates = run(F)
    for s in range(max(len(substates),len(states)-1)+1):
        cr,cc = substates[min(s,len(substates)-1)]
        pr,pc = states[min(s+1,len(states)-1)]
        assert np.array_equal(pr[:r],order[:r])
        assert np.array_equal(pr[r:r+len(A)],A[cc])
        assert np.array_equal(pc[:k],np.arange(k))
        if s: assert np.array_equal(pc[k:k+len(B)],B[cr])
    assert stats[1] <= child[1]+2
    return child


if __name__=='__main__':
    exhaustive()
    rng = np.random.default_rng(513971)
    for m,n,trials in [(208,4096,200),(256,16384,80),(304,65536,20)]:
        counts = Counter()
        good = early = nonzero = 0
        for _ in range(trials):
            M = rng.integers(2,size=(m,n),dtype=np.uint8)
            stats,states = run(M)
            counts[stats[0]] += 1
            child = projection(M,states,stats)
            if child is None: continue
            good += 1
            nonzero += child[2]>0
            early += stats[2]>=child[2]+2
        print((m,n),'T',dict(sorted(counts.items())),'projections',good,
              'positive child V',nonzero,'V gain >= 2',early,flush=True)
