"""Some close margins in Part I. Root intervals by rational bisection."""
from fractions import Fraction as F

def root(x,n=3,upper=True):
    x=F(x)
    lo,hi=F(0),max(x,F(1))
    for _ in range(65):
        t=(lo+hi)/2
        if t**n<x:
            lo=t
        else:
            hi=t
    return hi if upper else lo

def test(x,limit):
    print('%.8f < %s' % (x,limit))
    assert x<F(limit)

def matrix(t,d,e,target,r='.8',L='1.512'):
    d,e,r,L=map(F,(d,e,r,L))
    u=r+L*(2/d**2+t/e**2)/3
    v,w=((2*x+1/x**2)/3 for x in (d,e))
    D=target/9
    assert 0<w<4*D
    test(u*v*w/(2*u*v+2*u*w+2*v*w-u*u-v*v-w*w),D)
    assert 2*u*v+2*u*w+2*v*w-u*u-v*v-w*w>0

c2=root(2,upper=False)
c3=root(3,upper=False)
print('Physical and grid')
k=F('.031')*64
assert 4*13*(7-k*F(8,3))>(k*F(5,6))**2*18
test(F('8.209')*root(6),F('1.02')*F('14.625'))
test(F('3.25')/c2/F('.57')**2,'8.209')
test(2+F('1.19')*(1+root(4))**3+F('.19'),'27')
test(F('3.25')-root(F('.6'),upper=False)**5,'2.83')
test((F('.57')*root(F('1.5'))**5+3*F('2.83'))/c2,'8.209')
test(F('3.25')/c2,'2.58')
for d,e in [('1','2.55'),('1.4','2.55'),('1.4','3.4'),('2','3.4')]:
    rho=F(d)
    matrix(1+8*rho*rho,'1.6',e,F('4.95')*(1+5*(rho-1)/9))
matrix(3,'1.6','1.8',F('4.35'))
matrix(3,'1.6','1.8',F('4.35'),'.84','1.593')
test(F('2.58')+F('4.95')*root(F(4,3))**5/c3,'8.209')
test(F('2.58')+F('4.35')*root(F(4,3))**5/c3+F('1.08')*root(F(2,3))**5,'8.209')
for v in [F(0),F(1,9)]:
    test(F('3.25')*(1-v)/c2+(2+4*v/3)*F('3.96')/c3,'8.192')
print('Triple projections')
cuts=list(map(F,['1','1.35','1.6','1.8','2']))
for u,t in zip(cuts,cuts[1:]):
    for f in [F(2,5)*(2+1/u**2)/(2+u),max((2+v/u**2)/(2+(v+3)*u) for v in [1,2])]:
        test(t**2*root(f)**2/4,'.405')
print('Repeated rows and axes')
test(F('.279')+F('.158')*F('.8'),F(13,32))
test(F('.279')+root(F(5,9))**2*root(F('.8'))**5/4,F(13,32))
test(F('.279')+root(F('.4'))**5/root(6,upper=False),F(13,32))
test(root(F(1,2)+8*F(2,7))**2/8,F(13,32))
