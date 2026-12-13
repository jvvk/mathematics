"""Exact Hasse bad-characteristic classifiers for degrees 3..8.
Run each job separately under prior/low.py. No subprocesses, no factoring.
Usage: classify.py n [t_min t_max [first stop]]; first:stop slices the
lexicographic list *within each t*. Redirect to one file per job.
"""
import sys, signal
from functools import lru_cache
from math import comb
from flint import fmpz_mpoly_ctx, fmpz_mat, ctx
assert __debug__
ctx.threads=1
signal.alarm(1100)

def words(length, alphabet=0):
    if length==0:
        yield ()
        return
    for x in range(alphabet+2):
        for tail in words(length-1,max(x,alphabet)):
            yield (x,)+tail

def ring(n):
    return fmpz_mpoly_ctx.get(tuple('x'+str(i) for i in range(n)))

def forms(n,w):
    """H_k(f) at the assigned root, after eliminating the unmarked factor."""
    t=max(w)
    assert 1<=t<=n-2
    r=min(t,n-3) if n>=4 else 1
    C=ring(r)
    z=C.constant(0)
    one=C.constant(1)
    X=[z,*C.gens()]
    if n>=4 and t==n-2:
        # eliminate x_j via sum(x_i)=n*x_{w[-1]}, with j != w[-1].
        j=t if w[-1]!=t else t-1
        X.insert(j,z)
        X[j]=n*X[w[-1]]-sum(X)
    # coefficients indexed by offset from the top. The factor x^2 is implicit.
    g=[one]
    for x in X[1:]:
        g=[g[0]]+[g[i]-x*g[i-1] for i in range(1,len(g))]+[-x*g[-1]]
    g += [z]*(n-1-len(g))
    F=[]
    # If the residual factor has degree l, choose its coefficients h_1..h_l.
    f=g[:]
    for i,k in enumerate(range(n-1,1,-1),1):
        y=X[w[k-2]]
        H=comb(n,k)*one
        for j in range(1,i+1):
            H=H*y+comb(n-j,k)*f[j]
        if i<=n-2-t:
            for j in range(i,n-1):
                f[j]=f[j]-H*g[j-i]
        elif i==1 and n>=4:
            assert not H
        else:
            F.append(H)
    assert len(F)==r
    for i,h in enumerate(F,n-1-r):
        assert h and all(sum(m)==i for m in h.to_dict())
    return F

@lru_cache(None)
def mons(t,d):
    if d<0: return ()
    if t==1: return ((d,),)
    return tuple((i,)+e for i in range(d+1) for e in mons(t-1,d-i))

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

def bezout(F,t,a):
    """det of the successive divided differences, degree a in X."""
    C=ring(2*t)
    xy=C.gens()
    z=C.constant(0)
    # Expand all divided differences without polynomial division.
    D=[]
    for f in F:
        terms=f.to_dict()
        row=[]
        for j in range(t):
            dd={}
            for e,v in terms.items():
                for u in range(e[j]):
                    m=(0,)*j+(e[j]-1-u,)+e[j+1:]+e[:j]+(u,)+(0,)*(t-1-j)
                    assert m not in dd
                    dd[m]=v
            row.append(C.from_dict(dd))
        D.append(row)
    minors={0:C.constant(1)}
    for row in D:
        out={}
        for mask,v in minors.items():
            for j,d in enumerate(row):
                if mask>>j&1 or not d: continue
                u=mask | (1<<j)
                prod=v*d
                if (mask>>(j+1)).bit_count()%2: prod=-prod
                out[u]=out.get(u,z)+prod
        minors=out
    B=minors[(1<<t)-1]
    return {(e[:t],e[t:]):v for e,v in B.to_dict().items() if sum(e[:t])==a}

def strand(polys,degs,h):
    """Return monomials, selected columns of K1->S, and abs minor of K2->K1."""
    t=len(polys)
    S=mons(t,h)
    pos={m:i for i,m in enumerate(S)}
    cols=[(i,m) for i,d in enumerate(degs) for m in mons(t,h-d)]
    idx={c:j for j,c in enumerate(cols)}
    # Store the rows of the second differential sparsely.
    rows=[{} for c in cols]
    size=0
    for i,di in enumerate(degs):
        for j in range(i+1,t):
            for m in mons(t,h-di-degs[j]):
                for k,l,sign in ((i,j,1),(j,i,-1)):
                    for e,v in polys[l].items():
                        rows[idx[k,add(m,e)]][size]=sign*v
                size+=1
    # Choose independent rows over F_2. In these examples this always works.
    piv={}
    drop=[]
    for j,row in enumerate(rows):
        x=sum(1<<k for k,v in row.items() if v%2)
        while x:
            k=x.bit_length()-1
            if k in piv: x^=piv[k]
            else:
                piv[k]=x
                drop.append(j)
                break
        if len(drop)==size: break
    assert len(drop)==size
    den=1 if not size else abs(fmpz_mat([[rows[i].get(j,0) for j in range(size)]
                                         for i in drop]).det())
    assert den%2
    drop=set(drop)
    A=[]
    for j,(i,m) in enumerate(cols):
        if j not in drop:
            A.append([(pos[add(m,e)],v) for e,v in polys[i].items()])
    return pos,A,int(den)

def resultant(F):
    t=len(F)
    if t==1: return abs(int(next(iter(F[0].to_dict().values()))))
    polys=[{e:int(v) for e,v in h.to_dict().items()} for h in F]
    D=tuple(sum(next(iter(h))) for h in polys)
    s=sum(D)-t
    a=s//2
    b=s-a
    I,A,da=strand(polys,D,a)
    J,L,db=strand(polys,D,b) if b!=a else (I,A,da)
    N=len(I)+len(L)
    assert N==len(J)+len(A)
    M=fmpz_mat(N,N)
    for (x,y),v in bezout(F,t,a).items():
        M[I[x],J[y]]=v
    for col,vec in enumerate(A,len(J)):
        for i,v in vec: M[i,col]=v
    for row,vec in enumerate(L,len(I)):
        for j,v in vec: M[row,j]=v
    num=abs(int(M.det()))
    res,rem=divmod(num,da*db)
    assert rem==0 and res>0
    return res

def main(n,lo=1,hi=8,start=0,stop=None):
    assert 3<=n<=8
    seq=list(words(n-2))
    for t in range(lo,min(hi,n-2)+1):
        sub=[w for w in seq if max(w)==t]
        for w in sub[start:stop]:
            R=resultant(forms(n,w))
            if n in (4,8): assert R%2
            print(n,''.join(map(str,w)),hex(R),flush=True)

if __name__=='__main__':
    main(*map(int,sys.argv[1:]))
