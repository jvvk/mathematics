"""Boundary cases (written by Codex, OpenAI). Usage: python3 boundaries.py"""
import sys
sys.argv = [sys.argv[0], "none"]  # independent_check reads a mode at import; "none" runs nothing there
from independent_check import F, Wstar, check_star, mass, Z
from itertools import product
sets=intervals=0
examples=[(F(2,5),F(9,25),F(6,25)),(F(1,3),)*3,(F(1,4),)*4,
          (F(499999999,10**9),F(499999999,10**9),F(2,10**9)),
          (F(1,2),F(1,4),F(1,4))]
for a in examples:
    w,cm,_=check_star(a)
    coords=[sorted(set([Z,v,max(Z,v-w),min(v,w)])) for v in a]
    for v,c in zip(a,coords):
        for x in c:
            for z in c:
                if x<=z:
                    intervals+=1
                    assert (z-x)*(1-mass(v,w,z)+mass(v,w,x))<=w
    for y in product(*coords):
        sets+=1
        q=sum(y,Z)*(1-cm-sum((mass(v,w,z) for v,z in zip(a,y)),Z))
        assert q<=w
print(f'exact threshold tests: stars={len(examples)}; intervals={intervals}; center_sets={sets}; violations=0')
a=examples[0]; w=Wstar(a)
print(f'zero-mass boundary: a=(2/5,9/25,6/25); W={w}; m_small={mass(a[-1],w,a[-1])}')
for n in range(3,101):
    a=F(1,n)
    w=max(F(r,1)/(r/a+1/((n-r)*a)) for r in range(1,n))
    assert n*max(Z,1-w/a)<=1
    for r in range(1,n+1):
        b=min(a,F(1,r+1)); c=1-r*b
        assert F(r,1)/(r/b+1/c)<=w
print('symmetric stars n=3..100: exact W, center mass, all E cardinalities; violations=0')
