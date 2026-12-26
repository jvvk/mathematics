"""Checks of the hand proofs: product lemma on small sequences (pairs, triples), the identity in Lemma 10 and the
test for diameter-four trees, the branch formula of Section 4.3 on small trees, and class (c) of Theorem 1.
Exact arithmetic throughout; needs networkx and sympy.
"""
from itertools import product, combinations_with_replacement as multisets
from fractions import Fraction as Q
from math import comb,prod
from random import Random
from functools import cache
import networkx as nx
import sympy as sp

def multiply(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c
def trim(a):
    i=next(i for i,x in enumerate(a) if x)
    j=max(i for i,x in enumerate(a) if x)
    assert all(a[i:j+1])
    return i,a[i:j+1]
def strong(a):
    stop=False
    for x,y in zip(a,a[1:]):
        if stop and y>x:return False
        stop|=y<=x
    return True
def weak(a):
    m=a.index(max(a))
    return all(x<=y if i<m else x>=y for i,(x,y) in enumerate(zip(a,a[1:])))
def test(a,h,scale=1):
    return all(scale*((i+2+h)*x*z-(i+1+h)*y*y)<=x*y for i,(x,y,z) in enumerate(zip(a,a[1:],a[2:])))
def possible(a):
    lo,hi=0,None
    for i,(x,y,z) in enumerate(zip(a,a[1:],a[2:])):
        c=x*z-y*y
        b=x*y-(i+2)*x*z+(i+1)*y*y
        if not c and b<0:return False
        if c<0:lo=max(lo,Q(b,c))
        if c>0:hi=Q(b,c) if hi is None else min(hi,Q(b,c))
    return hi is None or lo<=hi
def P():
    seq=[a for d in range(5) for a in product(range(1,5),repeat=d+1)]
    good=[a for a in seq if possible(a)]
    lc=[a for a in seq if all(y*y>=x*z for x,y,z in zip(a,a[1:],a[2:]))]
    uni=list(filter(weak,seq))
    ties=0
    for a,b in multisets(good,2):
        p=multiply(a,b)
        assert strong(p)
        ties+=any(x==y for x,y in zip(p,p[1:]))
    short=[a for a in good if len(a)<=4 and max(a)<=3]
    for a,b,c in multisets(short,3):
        assert strong(multiply(multiply(a,b),c))
    for a,b in product(uni,lc):
        assert weak(multiply(a,b))
    print('P feasible, pairs, tied pairs, triples, LC products:',len(good),comb(len(good)+1,2),ties,comb(len(short)+2,3),len(uni)*len(lc))
    a=(1,1,10)
    print('control',a,'passes?',possible(a),'square',multiply(a,a))

# Max matching by include/exclude of the lowest remaining edge.
def direct(edges,weights=None):
    conflict=[sum(1<<j for j,f in enumerate(edges) if set(e)&set(f)) for e in edges]
    M=1<<len(edges)
    dp=[0]*M
    out=[0]*(len(edges)+1)
    out[0]=1 if weights is None else prod(a for a,b in weights)
    for m in range(1,M):
        i=(m&-m).bit_length()-1
        dp[m]=max(dp[m^(1<<i)],1+dp[m&~conflict[i]])
        out[dp[m]]+=1 if weights is None else prod(w[(m>>j)&1] for j,w in enumerate(weights))
    while not out[-1]:out.pop()
    return out
def shapes(budget,low=0):
    yield ()
    for d in range(low,budget):
        for tail in shapes(budget-1-d,d):
            yield (d,)+tail
def star_edges(ds,left=None):
    central=left is not None
    edges=[(0,1)] if central else []
    k=1+central+len(ds)
    for i,d in enumerate(ds):
        v=1+central+i
        edges.append((int(central and i>=left),v))
        edges.extend((v,k+j) for j in range(d))
        k+=d
    return edges
def d4(empties,q,M):
    e=[1]
    for p in empties:e=multiply(e,[M-p,p])
    s=len(empties)
    e.append(0)
    a=[x*q**j*M**(s-j)+(M**s-q**(j+1)*M**(s-j-1))*e[j+1] for j,x in enumerate(e[:-2])]
    return a+[q**s*e[s]]
def D4():
    j,q,z,t=sp.symbols('j q z t')
    A,B,C=[(1-z*q**(i+1))*t+(j+i+1)*z*q**i for i in range(3)]
    rhs=-q*z*t*t*(1-q)**2+z*t*(1-q)*((j+1)*(1-q)-2*q)-q*q*z*z
    res=sp.expand(A*C-B**2-rhs)
    assert res==0, res
    print('AC-B^2 residual',res)
    n=grid=0
    for ds in shapes(13):
        p=direct(star_edges(ds))
        a=d4([1<<(13-d) for d in ds],4096,8192)
        h,b=trim(a)
        assert b==[v<<(25*len(ds)-sum(ds)) for v in reversed(p)]
        assert test(b,h+1,13) and weak(p)
        n+=1
    for s in range(6):
        ed=star_edges([1]*s)
        for ps in multisets(range(5),s):
            for q in range(5):
                w=[v for p in ps for v in ((q,4-q),(p,4-p))]
                p=direct(ed,w)
                a=d4(ps,q,4)
                assert a==([0]*(s+1-len(p))+p[::-1])
                h,b=trim(a)
                assert test(b,1+h) and weak(p)
                if q==2:assert test(b,1+h,13)
                grid+=1
    print('D4 shapes, weighted grid:',n,grid)

def central(l,r):
    # Count subsets by number empty on each side via generating polynomials.
    side=[]
    for ds in (l,r):
        a=[1]
        for d in ds:a=multiply(a,[2*((1<<d)-1),1])
        side.append(a)
    c=[0]*(len(l)+len(r)+3)
    for i,x in enumerate(side[0]):
        for j,y in enumerate(side[1]):
            a,b=(1<<i)-1,(1<<j)-1
            for h,w in enumerate((2*a*b,2*a+2*b+1,1)):
                c[i+j+h]+=x*y*w
    h,p=trim(c)
    assert test(p,h) and sum(p)==1<<(1+len(l+r)+sum(l+r))
    return p[::-1]
def C100():
    n=small=big=0
    for l in shapes(11):
        for r in shapes(11-len(l)-sum(l)):
            if l>r:continue
            assert direct(star_edges(l+r,len(l)))==central(l,r)
            n+=1
            small+=max(len(l),len(r))<=3 and max(l+r,default=0)<=3 and len(l+r)+sum(l+r)<=10
    for i in (0,1,2,49,50):
        for a,b in product((0,1,17,120),repeat=2):
            central((a,)*i,(b,)*(100-i))
            big+=1
    print('C100 small, extended, size-100:',small,n,big)

def L():
    total=under=eq=0
    for n in range(1,7):
        for H in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
            edges=list(H.edges)
            for ds in product(range(1,5),repeat=n):
                if sum(ds)+n-1>13:continue
                full=edges[:]
                k=n
                for v,d in enumerate(ds):
                    full.extend((v,k+i) for i in range(d))
                    k+=d
                a=direct(full)[::-1]
                b=[0]*(n+1)
                w=[Q(1,(1<<d)-1) for d in ds]
                bound=sum(w)+sum(w[i]*w[j] for i,j in edges)/2
                for m in range(1<<n):
                    internal=[(i,j) for i,j in edges if m>>i&1 and m>>j&1]
                    factor=(1<<(len(edges)-len(internal)))*prod((1<<d)-1 for i,d in enumerate(ds) if not (m>>i&1))
                    for mu,x in enumerate(direct(internal)):
                        b[m.bit_count()-mu]+=factor*x
                assert a==b and all((j+1)*y<=bound*x for j,(x,y) in enumerate(zip(a,a[1:])))
                if bound<=1:assert test(a,0)
                under+=bound<=1
                eq+=bound==1
                total+=1
    print('L all, satisfying, equality:',total,under,eq)

if __name__=='__main__':
    import sys
    if sys.flags.optimize: raise SystemExit('run without -O: the checks use assert')
    P()
    D4()
    C100()
    L()
    print('PASS')
