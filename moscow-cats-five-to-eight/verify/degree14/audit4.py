from fractions import Fraction as F
from math import comb
import re
src=open('search.cpp').read()
for v,h in [('P',3),('Q',1)]:
 a=[int(i) for i in re.search(v+r'\[\]=\{(.*?)\}',src).group(1).split(',')]
 for i in range(1,8):
    x=F(500,399)**i
    assert a[i]==round(2*10**6*x**h/(x**4-1))
assert max(comb(14,i)*F(500,399)**i for i in range(8))<20000
assert 14*F(500,399)**7<68
assert 1-F(4,5)**17>F(977,1000)
print('Constants OK')
from stats4 import P
for k,p in enumerate(P,5):
 z=__import__('numpy').roots(p)
 print(k, 'min radius',min(abs(z)), 'max radius',max(abs(z)))
 if k>8:break
 s=open('k'+str(k)+('short' if k==5 else '')+'.txt').read().strip()
 a=[[0]*(len(p)-1) for _ in range(k)]
 for c in s+s[::-1]:
    for j,b in enumerate(a):
        t=b.pop()
        b.insert(0,int(c)==j)
        for i in range(len(b)):b[i]-=t*p[i]
 assert all(b==a[0] for b in a)
 print(k,len(s)*2,'all remainders equal')
