"""Exact finite tests for a chain of sheets and affine identities.
No random sampling. Not used to prove the manifold theorem.
"""
from fractions import Fraction as Q
from itertools import product
import sys
if not __debug__:
    sys.exit("run without python -O: the checks are assertions")

def chain():
    # h(x,y) > 0 on the i-th half-plane.
    hs = [(1,0,0),(0,1,0),(-1,0,0),(0,-1,0),
          (1,0,-1),(0,1,-1),(-1,0,1)]
    # Every sign pattern is seen here since all thresholds are 0 or 1.
    cells = [-1,0,Q(1,2),1,2]
    sheets = []
    adjacent = set()
    separated = set()
    for x,y in product(cells, repeat=2):
        a = [i for i,(u,v,c) in enumerate(hs) if u*x+v*y+c>0]
        sheets.append(sum(i-1 not in a for i in a))
        adjacent.update(i for i in a if i+1 in a)
        separated.update(i for i in a if i+2 in a)
    print("Chain: sign cells =",len(sheets))
    print("Adjacent overlaps start at",sorted(adjacent))
    print("Overlaps two steps apart start at",sorted(separated))
    print("Distinct points above a cell (rows x, columns y in -1,0,1/2,1,2):")
    for i in range(0,25,5):
        print(*sheets[i:i+5])
    assert min(sheets)>0 and max(sheets)>1
    assert adjacent==set(range(6)) and not separated

def affine_test():
    # Use the unnormalized covector m = det(A) A^{-T} n.
    count = 0
    for a,b,c,d in product(range(-2,3),repeat=4):
        D=a*d-b*c
        if D<=0: continue
        for u,v in product(range(-2,3),repeat=2):
            if u==v==0: continue
            m,n=d*u-c*v,-b*u+a*v
            x,y=Q(3,7),Q(-5,3)
            tx,ty=a*x+b*y+11,c*x+d*y-4
            hp,hm=Q(1,3),Q(2,5)
            fp,fm=D*hp+11*m-4*n,D*hm-11*m+4*n
            assert m*tx+n*ty-fp == D*(u*x+v*y-hp)
            assert fp+fm == D*(hp+hm)
            # Check the affine combination in proofs/round2-structure.md, (7): the unnumbered display in the proof of Proposition 4.7.
            e=Q(1 if u>=0 else -1,7)
            px,py=Q(-1,2),Q(3,4)
            zx,zy=x+e*(x-px),y+e*(y-py)
            assert (a*zx+b*zy+11 + e*(a*px+b*py+11))/(1+e) == tx
            assert (c*zx+d*zy-4 + e*(c*px+d*py-4))/(1+e) == ty
            count+=1
    print("Affine excess, width and combination identities:",count,"exact tests passed")

chain()
affine_test()
