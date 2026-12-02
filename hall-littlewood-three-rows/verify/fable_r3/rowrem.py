# Validate first-row (R1) and last-row (R2) removal formulas at q=t+1 against stored data and the engine.
import sys, os, itertools
import sys as _sys
if _sys.flags.optimize:
    print("REFUSED: run without python -O (checks use assert)"); _sys.exit(2)

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from eng import *
from mix import kostant_rows, load
from functools import lru_cache
@lru_cache(maxsize=None)
def gb(a):
    """generalized column: dict partition -> poly for Q'_a(t+1) in Q'(t) basis"""
    return lin_straighten(kostant_rows(a,[1]*len(a)))
def w(j):
    p=(1,)
    for x in j:
        if x>0: p=pmul(p,ppow(T1,x-1))
    return p
def strip(v): return tuple(x for x in v if x>0)
N=int(sys.argv[1])
r1=[0,0]; r2=[0,0]; bad1=0; bad2=0
for n in range(2,N+1):
    P,B=load(n)
    for mu in P:
        l=len(mu)
        if l<2: continue
        for lam in P:
            lam2=lam[1] if len(lam)>1 else 0
            # R1
            if lam2<mu[0] and lam[0]>=mu[0]:
                tot=()
                for j in compositions_bounded(lam[0]-mu[0],l-1):
                    c=tuple(x-y for x,y in zip(mu[1:],j))
                    tot=padd(tot,pmul(w(j),gb(c).get(lam[1:],())))
                r1[0]+=1
                if tot!=B[(lam,mu)]: r1[1]+=1
            # R2 : lam padded to length l ; need len(lam)<=l and lam_{l-1} > mu_l
            if len(lam)<=l:
                lp=lam+(0,)*(l-len(lam))
                if lp[l-2]>mu[l-1] and mu[l-1]-lp[l-1]>=0:
                    tot=()
                    for j in compositions_bounded(mu[l-1]-lp[l-1],l-1):
                        c=tuple(x+y for x,y in zip(mu[:-1],j))
                        tot=padd(tot,pmul(w(j),gb(c).get(strip(lp[:-1]),())))
                    r2[0]+=1
                    if tot!=B[(lam,mu)]: r2[1]+=1
            # count pairs with b != 0 not covered by R1 / R2
print('R1 (lam_2<mu_1) pairs tested, mismatches:',r1)
print('R2 (lam_{l-1}>mu_l) pairs tested, mismatches:',r2)
# generalized-vector instances of R1/R2 : (m,beta), (a,x) non-partition, against the engine itself
g1=[0,0]; g2=[0,0]
import random
random.seed(1)
for _ in range(400):
    l=random.choice([2,3,4])
    v=tuple(random.randint(-1,3) for _ in range(l))
    if sum(v)<1 or sum(v)>7: continue
    col=gb(v)
    for lam in partitions(sum(v)):
        lam2=lam[1] if len(lam)>1 else 0
        if lam2<v[0] and lam[0]>=v[0]:
            tot=()
            for j in compositions_bounded(lam[0]-v[0],l-1):
                c=tuple(x-y for x,y in zip(v[1:],j))
                tot=padd(tot,pmul(w(j),gb(c).get(lam[1:],())))
            g1[0]+=1; g1[1]+= tot!=col.get(lam,())
        if len(lam)<=l:
            lp=lam+(0,)*(l-len(lam))
            if lp[l-2]>v[l-1] and v[l-1]-lp[l-1]>=0:
                tot=()
                for j in compositions_bounded(v[l-1]-lp[l-1],l-1):
                    c=tuple(x+y for x,y in zip(v[:-1],j))
                    tot=padd(tot,pmul(w(j),gb(c).get(strip(lp[:-1]),())))
                g2[0]+=1; g2[1]+= tot!=col.get(lam,())
print('R1 on random integer vectors (tested, mismatches):',g1)
print('R2 on random integer vectors (tested, mismatches):',g2)
# false "general cut" (I) at k=1: lam_1>mu_2 : show the counterexample
P,B=load(4)
lam=(2,2); mu=(1,1,1,1)
tot=()
for j in compositions_bounded(1,3):
    c=tuple(x-y for x,y in zip(mu[1:],j)); tot=padd(tot,pmul(w(j),gb(c).get((2,),())))
print('naive cut at lam_1>mu_2 for (2,2),(1^4): formula',tot,'true',B[(lam,mu)])
# coverage: nonzero pairs not covered by R1, R2, or the prefix-sum factorisation Prop 4.5(1)
for n in range(2,N+1):
    P,B=load(n); nz=0; unc=0
    for mu in P:
        l=len(mu)
        for lam in P:
            if not B[(lam,mu)] or lam==mu: continue
            nz+=1
            lp=lam+(0,)*(l-len(lam))
            c1 = l>=2 and lp[1]<mu[0]
            c2 = l>=2 and lp[l-2]>mu[l-1]
            c3 = any(sum(lp[:k])==sum(mu[:k]) for k in range(1,l))
            if not (c1 or c2 or c3): unc+=1
    print('n',n,'nonzero offdiag pairs',nz,'not reducible by R1/R2/4.5(1):',unc)

fails={'R1 data':r1[1],'R2 data':r2[1],'R1 vectors':g1[1],'R2 vectors':g2[1]}
bad=[k for k,v in fails.items() if v]
if bad:
    print('VALIDATION FAILED:',bad); sys.exit(1)
print('ALL R1/R2 CHECKS PASS')
