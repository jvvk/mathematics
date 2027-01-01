"""Arb certificates with both gaps full."""
from verify import *
from extra_boxes import center,target
import more
slope=arb('.54')

def base(a,t):
    return 2*top(a,t)[0]*(t-2*a).cos()-1
def fix(a):
    v=center(a.mid()/D)*D
    p=v+arb(0,D/40)
    for j in range(5):
        g=base(a,jet(p))[1]
        assert g<0
        z=v-base(a,v)/g
        if not j:assert abs(z-v)<D/60
        p=z
        v=p.mid()
    return p
def assess(a):
    v=fix(a)
    X,Y=top(a,v)
    H=(v-a/2).cos()/(a/2).cos()
    K=(v-a/2).sin()/(a/2).cos()
    assert X<H<2*X and Y>K>0 and v>3*a and v+2*a<90*D-a/2
    large=a.mid()/D<arb('6.54')
    assert abs(v/D-center(a/D))<(arb('.002') if large else arb('.0005'))
    goal=more.target if large else target
    am=a.mid()
    vm=fix(am)
    fm=leg(am,vm)
    f=leg(a,v)
    vp=-base(jet(a),v)[1]/base(a,jet(v))[1]
    fp=leg(jet(a),jet(v,vp))[1]
    assert 1/fm-goal(am/D-8)>abs(fp/f**2+goal(jet(a/D-8))[1]/D)*abs(a-am),('target',a/D,fp,1/fm-target(am/D-8))
    t=jet(v)
    d=-leg(a,t)[1]
    return v,d
def mass(a,t,z,x,y):
    h=(z+t)/2
    X,Y=top(a,t)
    return ((h-x).sin()+(y-h).sin())/((t-z)/2).cos()+X*(2*x.sin()-y.sin())+Y*y.cos()
def correct(a,t,w,h):
    X,Y=top(a,t)
    U,V=top(a,w)
    return 1-(X+U)*h.cos()-(Y-V)*h.sin()
def local(a,v,d):
    b=90*D-a/2
    x,y=polygon(a,v)
    large=a.mid()/D<arb("6.54")
    r=D*(arb('.453') if large else arb('.166'))
    cap=D*arb('1.1')
    whole=arb(0,r)
    g0=v-2*a
    theta=g0+whole-arb(0).union(cap)
    # coefficient of correction for both sides varied equally
    k=correct(a,jet(v),jet(v),jet(g0))[1]
    assert k>0
    R=d.max(0)/k
    assert R<2*(x-theta).sin() and 2*x.sin()+2*R<1
    # Hessian of the two correction terms
    T=v+whole
    def hom(i,j):
        return correct(a,jet(T,i),jet(T,j),jet(T-2*a,i))[2]
    A=hom(1,0)
    B=hom(0,1)
    C=hom(1,1)-A-B
    assert leg(a,jet(v))[2]>0
    J=jet(theta)
    Z=correct(a,T,T,J)[1]
    assert Z>0
    # bound of uncorrected potential shortfall when dropping one atom
    V=correct(a,T,T,T-2*a)
    V=V.min(r*(abs(correct(a,jet(T),T,jet(T-2*a))[1])+abs(correct(a,T,jet(T),T-2*a)[1])))
    for h in subdiv(-r,r,48):
        t=v+h
        l=y+slope*h
        z=t-a
        u=t+a
        assert 0<theta<x and x<z-cap and t<l<u<b
        P=2*x.sin()-l.sin()
        Q=l.cos()
        m=P*b.sin()-Q*b.cos()
        assert m>R*((b-theta).sin()+(b+theta).sin()),('m',a/D,h/D,m,R)
        assert m<2*(u-l).sin()*(b-u).sin(),('upper',a/D,h/D,m)
        assert Q*u.cos()-P*u.sin()>2*R
        q=z-arb(0).union(cap)
        assert (t-l).cos()>(t-x).cos() and (q-x).cos()>(q-l).cos()
        assert l-x>2*(a+cap)
        lam=((t-l).cos()-(t-x).cos())/(1+(a+arb(0).union(cap)).cos())
        assert lam>R*Z and cap*lam>R*V,('widen',a/D,h/D,lam,R*Z,cap*lam,R*V)
        f=mass(a,jet(t),jet(z),x,jet(l,slope))
        assert f[2]+R*(A+B)>R*abs(C),('curvature',a/D,h/D,f[2],R,A,B,C)
if __name__=='__main__':
    for i in range(64000,66830):
        a=D*arb(2*i+1,1)/20000
        v,d=assess(a)
        assert cross(a,v)+2*leg(a,jet(v))[2]*(-base(jet(a),v)[1]/base(a,jet(v))[1])>0
        local(a,v,d)
    print('2830 checks')
    for s in ['6.4','6.45','6.5','6.54','6.55','6.6','6.65','6.68','6.68235328','6.683']:
        a=D*arb(s)
        v,d=assess(a)
        print(s,*[z.str(15) for z in [v/D,2*leg(a,v),d]])
