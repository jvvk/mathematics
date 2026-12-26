"""Subforest matching-number polynomial Z_T via the (A,B) recurrence (Chen-Yang Lemma 1).
Polynomials = lists of Python ints (exact)."""
import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")
from itertools import product
def padd(p,q):
    n=max(len(p),len(q)); r=[0]*n
    for i,c in enumerate(p): r[i]+=c
    for i,c in enumerate(q): r[i]+=c
    return r
def pmul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,c in enumerate(p):
        if c:
            for j,d in enumerate(q): r[i+j]+=c*d
    return r
def pscale(p,k): return [k*c for c in p]
def trim(p):
    p=list(p)
    while len(p)>1 and p[-1]==0: p.pop()
    return p
LEAF=([1],[0])
def root(children):
    """children: list of (A,B) pairs -> (A,B) of the tree with a new root joined to each child root."""
    A=[1]; S=[1]
    for a,b in children:
        A=pmul(A,padd(a,pscale(b,2)))
        S=pmul(S,padd(a,b))
    d=len(children)
    B=[0]+padd(pscale(S,2**d),pscale(A,-1))
    return trim(A),trim(B)
def Z(ab): return trim(padd(ab[0],ab[1]))
def unimodal(p):
    """True iff p (no leading/trailing zeros assumed) rises weakly then falls weakly."""
    i=0;n=len(p)
    while i+1<n and p[i]<=p[i+1]: i+=1
    while i+1<n and p[i]>=p[i+1]: i+=1
    return i==n-1
def viol(p):
    """indices k with p[k-1]>p[k]<p[j] for some j>k (strict valley)"""
    out=[]
    for k in range(1,len(p)-1):
        if p[k-1]>p[k] and any(p[j]>p[k] for j in range(k+1,len(p))): out.append(k)
    return out
def sym(branch):
    """spherically symmetric tree with branching numbers branch[0] at root, ..."""
    t=LEAF
    for d in reversed(branch): t=root([t]*d)
    return t
if __name__=="__main__":
    assert Z(root([LEAF]*3))==[1,7]
    assert Z(root([root([root([LEAF])])]))==[1,5,2]
    t=root([LEAF,LEAF,root([LEAF,LEAF])]); assert Z(t)==[1,13,18]
    import sys
    # search symmetric trees
    for depth in (2,3,4):
        for br in product(range(1,13),repeat=depth):
            n=1;tot=1
            for d in br: n*=d; tot+=n
            if tot>3000: continue
            z=Z(sym(br))
            if not unimodal(z): print("NONUNIMODAL",br,tot,viol(z)); sys.stdout.flush()
    print("done")
