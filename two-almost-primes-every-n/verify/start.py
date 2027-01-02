# Exploratory: histogram of the least Omega(ab) for small N. Not part of any proof; no assertion.
from collections import Counter
limit=2048
om=[0]*(limit+1)
sf=[True]*(limit+1)
for p in range(2,limit+1):
    if not om[p]:
        for k in range(p,limit+1,p):
            om[k]=1+om[k//p]
            sf[k]=sf[k//p] and k//p%p!=0
from math import gcd
for parity in [0,1]:
    c=Counter()
    for n in range(2+parity,limit+1,2):
        s=[om[i]+om[n-i] for i in range(1,n//2+1) if sf[i] and sf[n-i] and gcd(i,n)==1]
        c[min(s,default=-1)]+=1
    print(parity,sorted(c.items()))
