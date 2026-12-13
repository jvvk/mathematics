"""Rebuild systems by backward interpolation + Newton remainders.
Use different divided-difference order for a second resultant evaluation."""
import sys, signal
from math import comb
from classify import ring, resultant, strand, bezout
from flint import nmod_mat
from pathlib import Path
signal.alarm(1100)

def rebuild(n,w):
    t=max(w)
    r=max(1,min(t,n-3))
    C=ring(r)
    Z=C.constant(0)
    X=[Z]+list(reversed(C.gens()))
    if t>r:
        j=next(i for i in range(1,t+1) if i!=w[-1])
        X.insert(j,Z)
        X[j]=n*X[w[-1]]-sum(X)
    # g=f/x^2, stored in ascending powers
    g=[Z]*(n-2)+[C.constant(1)]
    for k in range(n-1,1,-1):
        x=X[w[k-2]]
        g[k-2]=-sum(comb(i,k)*g[i-2]*x**(i-k) for i in range(k+1,n+1))
    F=[]
    for x in reversed(X[1:]):
        q=[g[-1]]
        for v in reversed(g[1:-1]):
            q.append(v+x*q[-1])
        F.append(g[0]+x*q[-1])
        g=q[::-1]
    if t>r: assert not F.pop()
    assert len(F)==r
    return F

def modular(F,value):
    t=len(F)
    polys=[{e:int(v) for e,v in h.to_dict().items()} for h in F]
    D=tuple(sum(next(iter(h))) for h in polys)
    s=sum(D)-t
    a=s//2
    b=s-a
    I,A,da=strand(polys,D,a)
    J,L,db=strand(polys,D,b)
    N=len(I)+len(L)
    assert N==len(J)+len(A)==724
    entries=[(I[x],J[y],int(v)) for (x,y),v in bezout(F,t,a).items()]
    entries.extend((i,c,v) for c,col in enumerate(A,len(J)) for i,v in col)
    entries.extend((r,j,v) for r,row in enumerate(L,len(I)) for j,v in row)
    for p in (2147483647,1000000007,1000000009):
        assert da*db%p
        M=nmod_mat(N,N,p)
        for i,j,v in entries: M[i,j]=v%p
        x=int(M.det())
        assert (x*x-(value*da*db)**2)%p==0

def check(n,lo,hi):
    rows=Path(f'degree{n}.out').read_text().splitlines()
    for i,row in enumerate(rows[lo:hi],lo):
        _,word,h=row.split()
        F=rebuild(n,list(map(int,word)))
        if len(F)<5:
            v=resultant(F)
            assert v==int(h,16),word
            print(i,word,'agrees',flush=True)
        else:
            modular(F,int(h,16))
            print(i,word,'agrees modulo three primes up to sign',flush=True)
if __name__=='__main__':
    check(*map(int,sys.argv[1:]))
