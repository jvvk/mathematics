from fractions import Fraction as Q
from math import comb
def height(groups):
    a=[1]
    for d,n in groups:
        q=2**d-1
        b=[comb(n,j)*q**(n-j) for j in range(n+1)]
        c=[0]*(n+len(a))
        for i,v in enumerate(a):
            for j,w in enumerate(b):c[i+j]+=v*w
        a=c
    s=len(a)-1
    return [(1<<(s-j))*v+((1<<s)-(1<<(s-j-1)))*a[j+1] for j,v in enumerate(a[:-1])]+[1]
def bounds(a):
    r=[Q(y,x) for x,y in zip(a,a[1:])]
    lo=0;hi=float('inf')
    for j,(x,y) in enumerate(zip(r,r[1:])):
        if x==y:
            if x>1:return 1,0
        elif x>y:lo=max(lo,(y-1)/(x-y)-j-1)
        else:hi=min(hi,(1-y)/(y-x)-j-1)
    return float(lo),float(hi)
if __name__=='__main__':
    for d in [0,1,2,5,10,20,50,100,200,500]:
        a=height([(1,d),(25,100)])
        print(d,bounds(a))
