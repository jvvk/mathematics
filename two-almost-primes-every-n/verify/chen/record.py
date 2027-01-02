if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
from math import isqrt
import re
data=open('extend.out').read()+open('more.out').read()
rows=[list(map(int,re.findall(r'\d+',line))) for line in data.splitlines()]
pos=10000001
best=0
for lo,hi,count,q,n in rows:
    assert lo==pos and lo<=n<=hi and n%2 and hi%2 and (hi-lo)//2+1==count
    if q>best: best=q; at=n
    pos=hi+2
assert pos==4000000000003
def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))
c=0
for q in range(3,best+1,2):
    if prime(q):
        c+=1
        if prime(at-2*q):break
assert q==best and prime(best) and prime(at-2*q)
assert best==3617 and at==2929019798513, (best,at)
print('rows',len(rows),'total',sum(x[2] for x in rows),'max least q',best)
print(at,'=',at-2*q,'+ 2 *',q,'odd primes tested',c)
