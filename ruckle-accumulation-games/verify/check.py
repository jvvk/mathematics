
"""Independent checker for Ruckle-conjecture search certificates.
Claim certified by a file (n,k,N,H,tree): no family F of k-subsets of {0..n-1} that is an
up-set in the Gale order (S >= T iff s_i <= t_i for all i, sorted) has |F| >= N and tau*(F) < H.
"""
import sys, pickle, itertools
import numpy as np
from fractions import Fraction
from math import comb

if not __debug__:
    raise SystemExit("check.py relies on assert statements: run it without python -O")

def build(n,k):
    sets=list(itertools.combinations(range(n),k))
    idx={s:i for i,s in enumerate(sets)}
    arr=np.array(sets,dtype=np.int16)
    M=len(sets)
    U=[0]*M; D=[0]*M
    for i in range(M):
        geq=np.all(arr<=arr[i],axis=1)   # T with t_j <= s_j : T >= S_i (T higher)
        leq=np.all(arr>=arr[i],axis=1)   # T <= S_i
        U[i]=int(''.join('1' if b else '0' for b in geq[::-1]),2)
        D[i]=int(''.join('1' if b else '0' for b in leq[::-1]),2)
    return sets,idx,U,D

def pc(v): return bin(v).count('1')
def bits(v):
    while v:
        low=v&-v; yield low.bit_length()-1; v^=low

def check(cert):
    n,k,N,H,tree=cert['n'],cert['k'],cert['N'],Fraction(cert['H']),cert['tree']
    sets,idx,U,D=build(n,k)
    M=len(sets)
    pos=[0]
    nodes=[0]
    def node(I,A):
        nodes[0]+=1
        while True:
            slack=pc(I)+pc(A)-N
            if slack<0: break
            forced=0
            for i in bits(A):
                if pc(D[i]&A)>slack: forced|=1<<i
            if not forced: break
            I|=forced; A&=~forced
        e=tree[pos[0]]; pos[0]+=1
        if e[0]=='C':
            assert pc(I)+pc(A)<N, "count leaf invalid"
        elif e[0]=='L':
            y,mu=e[1]
            assert len(mu)==n-1 and all(Fraction(v)>=0 for v in mu)
            col=[Fraction(0)]*n
            tot=Fraction(0)
            for S,v in y.items():
                v=Fraction(v); assert v>=0
                assert I>>idx[tuple(S)]&1, "certificate uses a set not in I"
                tot+=v
                for j in S: col[j]+=v
            for i in range(n-1):
                col[i]+=mu[i]; col[i+1]-=mu[i]
            assert all(c<=1 for c in col), "dual infeasible"
            assert tot>=H, "dual value too small"
        elif e[0]=='B':
            q=idx[tuple(e[1])]
            assert A>>q&1, "branch element not available"
            node(I|(U[q]&A), A&~U[q])
            node(I, A&~D[q])
        else:
            raise AssertionError("bad/found leaf")
    node(0,(1<<M)-1)
    assert pos[0]==len(tree), "unused entries"
    return nodes[0]

def gsteps(n,k):
    vals={}
    for m in range(1,n+1):
        for t in range(1,min(m,k)+1):
            h=Fraction(m,t)
            v=sum(comb(m,j)*comb(n-m,k-j) for j in range(t,min(m,k)+1))
            vals[h]=max(vals.get(h,0),v)
    out=[];best=0
    for h in sorted(vals):
        if vals[h]>best:
            best=vals[h]; out.append((h,best))
    return out

if __name__=='__main__':
    import glob, os, json
    summary={}
    for f in sys.argv[1:]:
        c=pickle.load(open(f,'rb'))
        nn=check(c)
        print(f,"OK",nn,flush=True)
