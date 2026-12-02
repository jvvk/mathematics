# Independent straightening engine for generalized Q'_a(t).  Polys in t = tuples of ints (low->high).
import sys, json, itertools
from functools import lru_cache
sys.setrecursionlimit(100000)
def padd(p,q):
    n=max(len(p),len(q)); r=[0]*n
    for i,c in enumerate(p): r[i]+=c
    for i,c in enumerate(q): r[i]+=c
    while r and r[-1]==0: r.pop()
    return tuple(r)
def pmul(p,q):
    if not p or not q: return ()
    r=[0]*(len(p)+len(q)-1)
    for i,c in enumerate(p):
        if c:
            for j,d in enumerate(q): r[i+j]+=c*d
    while r and r[-1]==0: r.pop()
    return tuple(r)
def mono(k,c=1): return (0,)*k+(c,)
def coef_rule(s,r):
    """children of adjacent rise (s,r), s<r: list of ((x,y),poly)"""
    out=[((r,s),mono(1))]
    d=r-s
    if d%2==1:
        m=(d-1)//2
        for j in range(1,m+1): out.append(((r-j,s+j),padd(mono(j+1),mono(j-1,-1))))
    else:
        m=d//2
        for j in range(1,m): out.append(((r-j,s+j),padd(mono(j+1),mono(j-1,-1))))
        out.append(((r-m,s+m),padd(mono(m),mono(m-1,-1))))
    return out
def dadd(D,k,p):
    q=padd(D.get(k,()),p)
    if q: D[k]=q
    elif k in D: del D[k]
def vanishes(a):
    s=0
    for x in reversed(a):
        s+=x
        if s<0: return True
    return False
@lru_cache(maxsize=None)
def straighten(a):
    """a tuple of ints -> tuple of (partition, poly) ; resolves RIGHTMOST rise (any choice is valid)"""
    if vanishes(a): return ()
    for i in range(len(a)-2,-1,-1):
        if a[i]<a[i+1]:
            D={}
            for (x,y),c in coef_rule(a[i],a[i+1]):
                b=a[:i]+(x,y)+a[i+2:]
                for lam,p in straighten(b): dadd(D,lam,pmul(c,p))
            return tuple(sorted(D.items()))
    lam=tuple(x for x in a if x>0)
    return ((lam,(1,)),)
def partitions(n,mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    for k in range(min(n,mx),0,-1):
        for p in partitions(n-k,k): yield (k,)+p
def compositions_bounded(k,l):
    """all vectors j in Z>=0^l with sum k"""
    if l==0:
        if k==0: yield ()
        return
    for x in range(k+1):
        for r in compositions_bounded(k-x,l-1): yield (x,)+r
def lin_straighten(D):
    """D: dict vector->poly ; returns dict partition->poly"""
    R={}
    for a,c in D.items():
        for lam,p in straighten(a): dadd(R,lam,pmul(c,p))
    return R
def hperp(k,lam):
    """h_k^perp Q'_lam(t) as dict partition->poly"""
    D={}
    for j in compositions_bounded(k,len(lam)):
        dadd(D,tuple(x-y for x,y in zip(lam,j)),(1,))
    return lin_straighten(D)
def Cm(m,lam):
    """C_m Q'_lam(t) = sum_k B^t_{m+k} h_k^perp Q'_lam(t): the operator C_m of the paper (Lemma 3.2), NOT B^{t+1}_m.
    (Named Hq1 before v2, with a wrong docstring; unused by the checks.)"""
    D={}
    for k in range(sum(lam)+1):
        for j in compositions_bounded(k,len(lam)):
            dadd(D,(m+k,)+tuple(x-y for x,y in zip(lam,j)),(1,))
    return lin_straighten(D)
def neg(D): return any(c<0 for p in D.values() for c in p)
T1=(1,1)
def ppow(p,k):
    r=(1,)
    for _ in range(k): r=pmul(r,p)
    return r
def Dk(k,lam):
    """D_k Q'_lam(t) at q=t+1: sum_{|j|=k} (t+1)^{k-#j} Q'_{lam-j}"""
    D={}
    for j in compositions_bounded(k,len(lam)):
        dadd(D,tuple(x-y for x,y in zip(lam,j)),ppow(T1,k-sum(1 for y in j if y)))
    return lin_straighten(D)
def Hq(m,lam):
    """H^{q}_m Q'_lam(t) at q=t+1 = sum_k H^t_{m+k} D_k Q'_lam(t)"""
    D={}
    for k in range(sum(lam)+1):
        for j in compositions_bounded(k,len(lam)):
            dadd(D,(m+k,)+tuple(x-y for x,y in zip(lam,j)),ppow(T1,k-sum(1 for y in j if y)))
    return lin_straighten(D)
