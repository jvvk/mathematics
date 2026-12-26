"""Coefficientwise integer certificate for trees built around a central edge."""
from math import comb
from sys import argv

def prepare(limit):
    # For one copy, count choices giving 0,1,2 units of deficit from the two centers.
    w = {}
    for s in range(limit+1):
        for i in range(s+1):
            a,b=(1<<i)-1,(1<<(s-i))-1
            w[i,s-i]=(2*a*b, 2*(a+b)+1, 1)
    return w

def certify(limit):
    w=prepare(limit)
    groups=checks=0
    for n in range(limit+1):
        # n singly occurring arms, u on left and v on right.
        for u in range(n//2+1):
            v=n-u
            # Only t near n/2 can contribute. Cache binomial weights.
            splits={}
            for t in range(max(n//2-2,0), min(n,n//2+2)+1):
                splits[t]=[(a,t-a,comb(u,a)*comb(v,t-a))
                         for a in range(max(0,t-v),min(t,u)+1)]
            for d in range(limit-n+1):
                for e in range(limit-n-d+1):
                    groups+=1
                    h=d+e
                    for m in range(n%2,5,2):
                        # Desired coefficient in k C_k^2 -(k+1)C_{k-1}C_{k+1}+ C_{k-1}C_k
                        k=h+(n+m)//2
                        total=0
                        for r in range(3):
                            t=k-h-r
                            for a,b,weight in splits.get(t,()):
                                x=w[a+d,b+e][r]
                                yz=w[u-a+d,v-b+e]
                                val=0
                                if 0<=m-r<=2:val+=k*yz[m-r]
                                if 0<=m-1-r<=2:val+=yz[m-1-r]
                                if x: total+=weight*x*val
                            for a,b,weight in splits.get(t-1,()):
                                if 0<=m-r<=2:
                                    total-=(k+1)*weight*w[a+d,b+e][r]*w[u-a+d,v-b+e][m-r]
                        if total<0:raise SystemExit(f"FAIL: negative coefficient {(u,v,d,e,m,k,total)}")
                        checks+=1
    print("arm limit",limit,"groups",groups,"nonnegative coefficients checked",checks)
    if limit==100:
        assert (groups,checks)==(2343926,5882578), (groups,checks)
        print("PASS: Proposition 11 certificate, s <= 100")
if __name__=='__main__':
    import sys
    if sys.flags.optimize: raise SystemExit('run without -O')
    certify(int(argv[1]) if len(argv)>1 else 100)
