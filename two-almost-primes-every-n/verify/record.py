if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
from math import isqrt

def least(n):
    for k in range(3,isqrt(n)+1,2):
        if n%k==0:return k
    return n
n=92635306249
seen=0
for q in range(3,2720,2):
    if least(q)!=q:continue
    seen+=1
    p=n-2*q
    if least(p)==p:
        assert p!=q and q==2719
        print(n,"=",p,"+ 2 *",q,"odd primes tried",seen)
        break
else:raise AssertionError
