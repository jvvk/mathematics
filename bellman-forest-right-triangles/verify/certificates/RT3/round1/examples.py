"""Numerical enclosures for the report, using verify.py intervals."""
from verify import I,S,conv,root,sq,arc,critical,atan_small
from near30 import sharp
def atan(x):
    for _ in range(2):x=x/(1+root(1+x*x))
    return 8*atan_small(x/(1+root(1+x*x)))
pi=16*atan(conv(1)/5)-4*atan(conv(1)/239)
def degrees(x):return 180*x/pi
def tangent(t):
    u=pi*t/180
    def series(start,offset):
        x=start;v=x
        for i in range(1,11):
            j=2*i+offset
            x=-x*u*u/(j*(j-1));v+=x
        err=max(-x.l,x.h)
        return v+I(-err,err)
    return series(u,1)/series(conv(1),0)
def show(x,n):
    unit=10**(15-n)
    v=(x.l+unit//2)//unit
    assert abs(x.h-v*unit)*2<unit and abs(x.l-v*unit)*2<unit,(x,n)
    return '%d.%0*d'%(v//(10**n),n,v%(10**n))
if __name__=='__main__':
    for k in [conv(564)/1000,conv(7)/10,I(784977858690000,784977858700000)]:
        t=degrees(atan(k))
        print('endpoint',show(t,6),show(90-t,6))
    for t in [conv(59)/2,30,35,36,37,38,39,40,42,45]:
        k=tangent(t)
        if t==30:L=(3*root(conv(2))-root(conv(6)))/2
        elif t<30:L=sharp(k)
        elif critical(k)<0:L=arc(k)[0]
        else:L=1/root(1+sq(1/(3*k)))
        print(t,show(L,8))
