"""Rational upper/lower bounds using consecutive Taylor sums for exp(-x)."""
from fractions import Fraction as F

def bounds(x):
    assert 0<=x<20
    y=s=F(1)
    for j in range(1,81):
        y*=-x/j
        s+=y
    return s-y,s

for row in [('3.99','.17','.057','.1554','2.55','.096','.291','.295')]:
    L,K,x,y,t,u,C0,G0=map(F,row)
    A=L-2*K
    a=F(4,3)+6*x+2*y
    b=F(2,3)+4*x
    V=(F(2,3)+2*x+y)/(4*x*y)
    assert A-a>1/F('1.09') and a>b
    assert bounds(t/F('1.09'))[0]>u
    low,high=bounds(2*K*t)
    B=(1-low)/(6*K*K*t)+(2*K*t-1+high)/(2*K*K*t*t)
    Q=(bounds((A-a)*t)[1]-bounds((A-b)*t)[0])/t
    C=B*V*Q+(1+1/(3*K))*bounds(A*t)[1]
    G=1-bounds(A*u)[1]
    assert C<C0<G0<G
    print('L',L,'cost <',C0,'margin >',G0)
