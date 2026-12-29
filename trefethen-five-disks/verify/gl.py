if not __debug__:
    raise SystemExit("run without -O: every check here is an assert")
import mpmath as m
from fractions import Fraction as F
m.mp.dps=80
for n in range(1,13):
 x,w=m.gauss_quadrature(n,'legendre')
 prev=-1
 for a,b in zip(x,w):
    z=float(a)
    l,h=F(z)-F(1,2**54),F(z)+F(1,2**54)
    assert prev<l<h<1
    prev=h
    def P(t):
        u,v=1,0
        for i in range(1,n+1): u,v=((2*i-1)*t*u-(i-1)*v)/i,u
        return u
    assert P(l)*P(h)<0
    # interval derivative via refinement
    for _ in range(80):
        t=(l+h)/2
        if not P(t):l=h=t;break
        if P(t)*P(l)>0:l=t
        else:h=t
    t=(l+h)/2
    p,q=1,0
    for i in range(1,n+1):p,q=((2*i-1)*t*p-(i-1)*q)/i,p
    deriv=n*(q-t*p)/(1-t*t)
    assert abs(deriv)>2**30*(h-l)
    low=(abs(deriv)-2**30*(h-l))**2*(1-(abs(t)+(h-l))**2)
    high=(abs(deriv)+2**30*(h-l))**2*(1-max(0,abs(t)-(h-l))**2)
    assert 0<1/high<=1/low
    assert F(float(b/2))*(1-F(1,2**52)) < 1/high <= 1/low < F(float(b/2))*(1+F(1,2**52))
    print(n,z.hex(),float(b/2).hex())
