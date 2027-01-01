from check import *

def coefficients(m):
    x=bracket(conv(0),m)
    def two(u,d=0,h=0):
        return Jet(Jet(conv(u),conv(d)),Jet(conv(d),conv(h)))
    def f(t,r):
        return xyz(two(0,t),two(x,r),m)
    s=1 if m=='D0' else -1
    fx=f(0,1).d.x
    dx=-s*f(1,0).d.x/(s*fx)
    ddx=-s*f(1,dx).d.d/(s*fx)
    z=xyz(two(0,1),two(x,dx,ddx),m,True)
    def angle2(j):
        u=z['c'+j];v=z['s'+j]
        return u.x.x*v.d.d-v.x.x*u.d.d
    cd,sd,cb,sb=[z[j].x.x for j in 'cd sd cb sb'.split()]
    h=gap(cd,sd,cb,sb)
    C=2*(sd+h)
    B=2*(cd-3+rt(1+9*x*x))
    if m=='S':
        W2=2*(z['P'].d.d+angle2('b')-angle2('d'))
    else:
        W2=(z['P']+z['Q']).d.d+angle2('b')-angle2('d')+angle2('B')-angle2('H')+h
    D=W2/2-2*C/3
    for j in [B,D]:
        assert type(j.l)==int and type(j.h)==int
        print(m,j.l,j.h)
    return D
if __name__=='__main__':
    v=coefficients('S')-coefficients('D0')
    print('difference',v.l,v.h)
    assert v>0
