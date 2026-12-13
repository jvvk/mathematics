"""Coefficient checks and exhaustive binary calculations for ROUTE §7."""
from math import comb
from itertools import product
from collections import Counter
for T in [1,2,4,8,16,32,64,128]:
    for d,q in ((12,8),(4,8),(10,4)):
        for j in range(d*T+1):
            assert (comb(d*T,j)-(0 if j%T else comb(d,j//T)))%q==0
print('binomial compression for T=1,2,...,128 (powers of two) OK')
D={i:(comb(12,i)-(comb(4,i-8) if i>=8 else 0))%8 for i in range(1,13)}
assert {i:v for i,v in D.items() if v and i!=4}=={1:4,2:2,3:4,6:4,8:6,10:4}
print('difference coefficients mod 8',D)
print('order 2 coefficients mod 4',[comb(10,i)%4 for i in range(11)])
counts=Counter()
for marks in product((0,1),repeat=11):
    s=(0,)+marks
    if s[4] or not s[8]: continue
    b=[0]*12+[1]
    for k in range(11,0,-1):
        if s[k]:
            b[k]=-sum(comb(12-k,i-k)*b[i] for i in range(k+1,13))
    f1=sum(comb(12,i)*b[i] for i in range(13))
    assert f1%2==0
    first=(s[2]==1 and s[10]==0)
    assert (f1%4==0)==first
    if first:
        second=(not s[1] if s[11] else s[1] and s[3]!=s[9])
        assert (f1%8==0)==bool(second)
    counts[f1%8]+=1
print('binary endpoint mod 8 census',sorted(counts.items()))
