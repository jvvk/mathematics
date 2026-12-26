"""Independent certificate for Proposition 11 (shares no code with certificate.py).

Bivariate generating polynomials keep both left-right orientations; every coefficient of (3) for s <= 100 is
evaluated exactly and must be nonnegative.
"""
import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")
# Exact bivariate generating polynomial for a fixed monomial type.
# y,z count deficit in copies 1,2. Suppress (yz)^(d+e).
# W(i,j;y) = sum_{a,b} 2^(ai+bj) basis[a,b](y)
from itertools import product
from math import comb
basis={(0,0):(2,-3,1),(0,1):(-2,2),(1,0):(-2,2),(1,1):(2,)}
def forms(u,v):
    n=u+v
    # For each pair of basis terms, split each single by multiplying
    # a linear form. Pack y powers in an integer, z exponent by homogeneity.
    width=2*n+1
    mask=(1<<width)-1 # all coefficients <= 4^n
    table={}
    for ((a,b),f),((c,g),q) in product(basis.items(),repeat=2):
        idx=3*(a+c)+b+g
        p=((1<<(width+a))+(1<<c))**u*((1<<(width+b))+(1<<g))**v
        for t in range(n+1):
            val=p&mask
            p >>= width
            for i,F in enumerate(f):
                for j,Q in enumerate(q):
                    x,y=t+i,n-t+j
                    if abs(x-y)<=2:
                        table.setdefault((x,y),[0]*9)[idx]+=val*F*Q
        assert not p
    for k in range(n+3):
        A,B,C=[table.get(key,[0]*9) for key in [(k,k),(k,k-1),(k-1,k+1)]]
        slope=[x-z for x,z in zip(A,C)]
        const=[k*s+y-z for s,y,z in zip(slope,B,C)]
        if any(slope) or any(const):
            yield k,const,slope
def check(limit):
    groups=possible=checked=zeros=0
    for u in range(limit+1):
        for v in range(limit-u+1):
            n=u+v
            groups+=comb(limit-n+2,2)
            possible+=(n+3)*comb(limit-n+2,2)
            for k,base,slope in forms(u,v):
                for d in range(limit-n+1):
                    a,b,c=[base[i]+(base[i+3]<<d)+(base[i+6]<<(2*d)) for i in range(3)]
                    f,g,h=[slope[i]+(slope[i+3]<<d)+(slope[i+6]<<(2*d)) for i in range(3)]
                    for e in range(limit-n-d+1):
                        r=d+e
                        val=a+(b<<e)+(c<<(2*e))+r*(f+(g<<e)+(h<<(2*e)))
                        if val<0: raise SystemExit(f'FAIL: negative coefficient {(u,v,d,e,k+r,val)}')
                        zeros+=val==0
                        checked+=1
    print('ordered types',groups,'positions',possible,'nonzero forms evaluated',checked,'zero evaluations',zeros,'negative 0')
    print('PASS: independent certificate of Proposition 11, s <= 100')

if __name__=='__main__':
    check(100)
