"""All expressions are affine in seven integer variables, constant last.
Every constraint means expression <= 0. No external packages.
"""
from math import gcd
class Row(tuple):
    def __add__(a,b):
        if isinstance(b,int): return Row(a[:-1]+(a[-1]+b,))
        return Row(x+y for x,y in zip(a,b))
    __radd__=__add__
    def __neg__(a):return Row(-x for x in a)
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return -a+b
    def __rmul__(a,b):return Row(x*b for x in a)

i,j,x,y,z,w,t,one=[Row(int(l==h) for l in range(8)) for h in range(8)]
calls=splits=0

def eliminate(rows):
    # None certifies infeasibility. Otherwise return a rational test point
    # (last component is the denominator), used only for choosing branches.
    seen={}
    for a in rows:
        v=a[:-1]
        g=gcd(*v)
        if not g:
            if a[-1]>0:return None
            continue
        if g>1:v=tuple(r//g for r in v)
        c=-(-a[-1]//g)
        if v in seen and seen[v]>=c:continue
        nv=tuple(-r for r in v)
        if nv in seen and seen[nv]+c>0:return None
        seen[v]=c
    if not seen:return [0]*7+[1]
    A=[v+(c,) for v,c in seen.items()]
    opts=[]
    for h in range(7):
        p=sum(a[h]>0 for a in A)
        n=sum(a[h]<0 for a in A)
        if p+n:opts.append((p*n-p-n,max(abs(a[h]) for a in A),h))
    _,_,h=min(opts)
    pos=[a for a in A if a[h]>0]
    neg=[a for a in A if a[h]<0]
    B=[a for a in A if not a[h]]
    for a in pos:
        for b in neg:
            B.append(tuple(a[h]*s-b[h]*r for r,s in zip(a,b)))
    v=eliminate(B)
    if v is None:return None
    low=high=None
    for a in pos+neg:
        n=-dot(a,v)
        if a[h]>0:
            if high is None or high[0]*a[h]>n*high[1]:high=(n,a[h])
        else:
            if low is None or low[0]*(-a[h])<(-n)*low[1]:low=(-n,-a[h])
    if low is None or low[0]<=0:
        if high is None or high[0]>=0:return v
        num,den=high
    else:num,den=low
    v=[r*den for r in v]
    v[h]=num
    return v

def dot(a,b):return sum(x*y for x,y in zip(a,b))

def exclude(rows,clauses=(),depth=0):
    """Prove impossibility of rows AND a list of OR clauses."""
    global calls,splits
    calls+=1
    pt=eliminate(rows)
    if pt is None:return
    if depth>60:raise RuntimeError(('depth',pt))
    if clauses:
        margin,k=max((min(dot(a,pt) for a in cl),k) for k,cl in enumerate(clauses))
        if margin>0:
            for a in clauses[k]:
                exclude(rows+[a],clauses[:k]+clauses[k+1:],depth+1)
            return
    for h,val in enumerate(pt[:-1]):
        if val%pt[-1]:
            splits+=1
            a=[i,j,x,y,z,w,t][h]-val//pt[-1]
            exclude(rows+[a],clauses,depth+1)
            exclude(rows+[1-a],clauses,depth+1)
            return
    # Release edit (Claude, 2026-12-31): AssertionError instead of ValueError, so the mutation runner counts
    # an unrefuted system as a rejection. The condition and the outcome (failure) are unchanged.
    raise AssertionError(('not excluded',pt))
