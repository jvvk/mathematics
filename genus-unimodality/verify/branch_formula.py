"""Independent validation on small central-edge trees."""
import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import combinations_with_replacement
from math import prod
from small import counts
from certificate import prepare

W = prepare(6)

def validate(left,right):
    ds=left+right
    s=len(ds)
    edges=[(0,1)]
    n=2+s
    for i,d in enumerate(ds):
        edges.append((int(i>=len(left)),2+i))
        edges.extend((2+i,n+j) for j in range(d))
        n+=d
    raw=counts(n,edges)
    c=[0]*(s+3)
    for mask in range(1<<s):
        empty=[i for i in range(s) if mask>>i&1]
        a=sum(i<len(left) for i in empty)
        scale=prod(2*((1<<d)-1) for i,d in enumerate(ds) if i not in empty)
        for r,w in enumerate(W[a,len(empty)-a]):
            c[len(empty)+r]+=w*scale
    assert c[::-1]==raw+[0]*(len(c)-len(raw))
    assert all(k*c[k]**2+c[k-1]*c[k]>=(k+1)*c[k-1]*c[k+1] for k in range(1,len(c)-1))

if __name__=='__main__':
    cnt=0
    sides=[s for n in range(4) for s in combinations_with_replacement(range(4),n)]
    for left in sides:
        for right in sides:
            if left<=right and sum(left+right)+len(left+right)<=10:
                validate(left,right)
                cnt+=1
    print('central-edge formula vs direct edge-subset enumeration:',cnt,'passed')
