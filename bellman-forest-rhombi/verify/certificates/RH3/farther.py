from complete import *
from switch import gap,wroot
import deep,nextband,eighth,ninth,tenth,eleventh
def check(a):
    v=fix(a)
    last=a.mid()/D<arb('6.3')
    small=a.mid()/D<arb('6.2')
    tiny=a.mid()/D<arb('6.1')
    tenthband=a.mid()/D<6
    assert abs(v/D-center(a/D))<(arb('.015') if a.mid()/D<arb('5.96') else arb('.012') if tenthband else arb('.011') if tiny else arb('.008') if small else arb('.005'))
    goal=eleventh.target if a.mid()/D<arb("5.96") else tenth.target if tenthband else ninth.target if tiny else eighth.target if small else nextband.target if last else deep.target
    am=a.mid()
    vm=fix(am)
    fm=leg(am,vm)
    f=leg(a,v)
    vp=-base(jet(a),v)[1]/base(a,jet(v))[1]
    fp=leg(jet(a),jet(v,vp))[1]
    assert 1/fm-goal(am/D-8)>abs(fp/f**2+goal(jet(a/D-8))[1]/D)*abs(a-am)
    X,Y=top(a,v)
    H=(v-a/2).cos()/(a/2).cos()
    K=(v-a/2).sin()/(a/2).cos()
    assert X<H<2*X and Y>K>0 and v>3*a and v+2*a<90*D-a/2
    d=-leg(a,jet(v))[1]
    assert d>0
    if a.mid()/D<6:
        if a.mid()/D<arb('5.9624'):
            local2(a,wroot(a),d,True)
        if a.mid()/D>arb('5.9623'):
            local2(a,v,d)
    else:local2(a,v,d)
def local2(a,v,d,iswide=False):
    b=90*D-a/2
    x,y=polygon(a,v)
    h0=gap(a,v) if iswide else arb(0)
    if iswide:
        X,Y=top(a,v)
        H=(v-(a+h0)/2).cos()/((a+h0)/2).cos()
        J=(v-(a+h0)/2).sin()/((a+h0)/2).cos()
        x=((2*X-H)/J).atan()
        y=((H-X)/(Y-J)).atan()
        d=-mass(a,jet(v),jet(v-a-h0),x,y)[1]
        assert d>0 and abs(v/D-center(a/D))<(arb('.022') if a.mid()/D<arb('5.96') else arb('.012')) and h0<D*arb('.154')

    slope=arb('.46')
    last=a.mid()/D<arb('6.3')
    small=a.mid()/D<arb('6.2')
    tiny=a.mid()/D<arb('6.1')
    tenthband=a.mid()/D<6
    r=D*(arb('.975') if last else arb('.805'))
    low=-D*(arb('.905') if last else arb('.805'))
    cap=D*(arb('1.51') if last else arb('1.3'))
    if small:r,low,cap=D*arb('.608'),-D*arb('.558'),D*arb('1.58')
    if tiny:slope=arb('.68')
    if tiny:r,low,cap=D*arb('.611'),-D*arb('.511'),D*arb('1.62')
    if tenthband:r,low=D*arb('.612'),-D*arb('.552')
    if a.mid()/D<arb("5.96"):r,low=D*arb('.497'),-D*arb('.562')
    whole=low.union(r)
    g0=v-2*a-h0
    theta=v-2*a+whole-arb(0).union(cap)
    # coefficient of correction for both sides varied equally
    k=correct(a,jet(v),jet(v),jet(g0))[1]
    assert k>0
    R=d.max(0)/k
    sigma=arb('.07') if tenthband else arb(0)
    assert R>sigma*cap
    Rmax=R+sigma*h0.max(0)
    assert Rmax<2*(x-theta).sin() and 2*x.sin()+2*Rmax<1
    # Hessian of the two correction terms
    T=v+whole
    def hom(i,j):
        return correct(a,jet(T,i),jet(T,j),jet(T-2*a-h0,i))[2]
    A=hom(1,0)
    B=hom(0,1)
    C=hom(1,1)-A-B
    assert leg(a,jet(v))[2]>0
    J=jet(theta)
    Z=correct(a,T,T,J)[1]
    assert Z>0
    for h in subdiv(low,r,64):
        t=v+h
        l=y+slope*h
        z=t-a
        u=t+a
        assert 0<theta<x and x<z-cap and t<l<u<b
        P=2*x.sin()-l.sin()
        Q=l.cos()
        m=P*b.sin()-Q*b.cos()
        assert m>Rmax*((b-theta).sin()+(b+theta).sin()),('m',a/D,h/D,m,R)
        assert m-(R+sigma*(h0-cap))*((b-theta).sin()+(b+theta).sin())<2*(u-l).sin()*(b-u).sin(),('upper',a/D,h/D,m)
        assert Q*u.cos()-P*u.sin()>2*Rmax
        q=z-arb(0).union(cap)
        assert (t-l).cos()>(t-x).cos() and (q-x).cos()>(q-l).cos()
        assert l-x>2*(a+cap)
        lam=((t-l).cos()-(t-x).cos())/(1+(a+arb(0).union(cap)).cos())

        f=mass(a,jet(t),jet(z-h0),x,jet(l,slope))
        strength=f[2]+R*(A+B)-R*abs(C)
        assert strength>0,('curvature',a/D,h/D,f[2],R,A,B,C)
        if tenthband:
            def widen(t,w,l):
                X,Y=top(a,t)
                U,V=top(a,w)
                th=t-2*a-h0
                return ((t-l).cos()-(t-x).cos())/(1+(a+h0).cos())-R*((X+U)*th.sin()-(Y-V)*th.cos())-sigma*correct(a,t,w,th)
            aa=abs(widen(jet(t),T,jet(l,slope))[1])
            bb=abs(widen(t,jet(T),l)[1])
            c2=correct(a,t,T,jet(theta))
            assert c2[2]>0
            cc=(R+sigma*(h0-cap))*c2[2]+sigma*c2[1]
            assert aa<arb('.070') and bb<arb('.045') and strength>arb('.12') and 4*arb('.12')*cc>arb('.115')**2,('quadratic',a/D,h/D,aa,bb,cc,strength)
        elif tiny:
            assert strength>arb('.105'),('strength',a/D,h/D,strength)
            short=R*correct(a,t,T,jet(t-2*a))[1]-lam
            if not short<0:
                curv=R*2*correct(a,t,T,jet(theta))[2]
                assert curv>0 and h<0 and short*short<2*curv*arb('.105')*h*h,('cost',a/D,h/D,short,curv,strength)
        else:assert lam>R*Z
if __name__=='__main__':
    for i in range(59000,64000):
        a=D*arb(2*i+1,1)/20000
        check(a)
    print('5000 checks')
