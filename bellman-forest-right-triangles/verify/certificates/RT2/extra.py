from round1.verify import *
from verify2 import sharp
from capverify import fun,solve
from asym import cap
def high(k):
    h=bracket(k)
    _,sa,ca,sb,cb,z,X,y=data(k,h)
    assert sa>0 and 0<sb<k/root(1+k*k)
    c=1/root(1+k*k);s=k*c;r=1/k
    assert ((X-z)/c+(X-y)/s)>root(conv(2))
    assert (X-z)*(r+1)>c*root(conv(2)) and X>s
    sharp(k,sa,ca,sb,cb,sb,cb)
def compare(k):
    try:
        h=solve(k)
        _,x,w,D,m,n,ca,sa,cb,sb,p,A=fun(k,h)
        c=1/root(1+k*k);s=k*c
        W=2*(p+c*A+s*atan_small((sb*ca-cb*sa)/(ca*cb+sa*sb)))
        assert ca<s and n>0 and m>0 and cb>0 and sb>sa and W>cap(k)
        return 1
    except (AssertionError,ValueError):
        assert k.h-k.l>S//1000000
        m=(k.l+k.h)//2
        return compare(I(k.l,m))+compare(I(m,k.h))
if __name__=='__main__':
    assert __debug__
    for j in range(7000,7850):
        high(I(j*S//10000,(j+1)*S//10000))
    print("PASS unified arc checks")
    print("PASS strict gap lower interval",sum(compare(I(j*S//1000,(j+1)*S//1000)) for j in range(521,564)))
