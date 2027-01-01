"""Run python3 -B verify.py with python-flint. Angles in radians internally."""
from finite import arb,D,pred,target
from flint import arb_series,ctx
import round2.analytic as old
ctx.prec=158
ctx.cap=3
assert __debug__
def arcpred(a):
    z=(a/D-8)
    return old.vec(*[D*t for t in (arb('28.613298')+z*(arb('-.921309')+z*arb('.09855')),
         arb('6.46159')+z*(arb('.670466')-z*arb('.0147')),
         arb('19.014432')+z*(arb('.360918')-z*arb('.04535')))])
old.pred=arcpred
def jet(x,k=1):return arb_series([x,k],3)
def top(a,t):
    b=90*D-a/2
    q=((b-t-a)/2).tan()
    return b.cos()+q*b.sin(),b.sin()-q*b.cos()
def leg(a,t):
    X,Y=top(a,t)
    H=(t-a/2).cos()/(a/2).cos()
    K=(t-a/2).sin()/(a/2).cos()
    return ((2*X-H)**2+K**2).sqrt()+((H-X)**2+(Y-K)**2).sqrt()
def cross(a,t):
    return leg(jet(a),jet(t))[2]-leg(jet(a),t)[2]-leg(a,jet(t))[2]
def proot(a):
    m=D*pred(a.mid()/D-8)
    h=D/100
    P=m+arb(0,h+2*abs(a-a.mid()))
    for i in range(5):
        r=leg(a,jet(P))[2]*2
        assert r>0
        Z=m-(leg(a.mid(),jet(m))[1]+cross(a,m)*(a-a.mid()))/r
        if not i:assert abs(Z-m)<h-2*abs(a-a.mid()),(a/D,(Z-m)/D)
        P=Z
        m=P.mid()
    return P
def polygon(a,t):
    X,Y=top(a,t)
    H=(t-a/2).cos()/(a/2).cos()
    K=(t-a/2).sin()/(a/2).cos()
    x=((2*X-H)/K).atan()
    y=((H-X)/(Y-K)).atan()
    return x,y
def fun(a,t,x,y,w,arc):
    X,Y=top(a,t)
    R=X*(w.sin()+x.sin()-y.sin())+Y*(w.cos()-x.cos()+y.cos())
    if arc:
        e=t-a-x
        d=y-t
        return R+y-x+2*(e.sin()-e+d.sin()-d)
    return R+((t-a/2-x).sin()+(y-t+a/2).sin())/(a/2).cos()
def conditions(a,t,x,y,w,arc):
    b=90*D-a/2
    z=t-a
    u=t+a
    A=w.sin()+x.sin()-y.sin()
    B=w.cos()-x.cos()+y.cos()
    m=(A*b.sin()-B*b.cos())/(b-u).sin()
    k=(B*u.cos()-A*u.sin())/(b-u).sin()
    assert 0<x<z<t<y<u<b and k>0 and 0<m<2*(u-y).sin(),('atoms',*[h/D for h in (a,t,x,y,w,m,2*(u-y).sin())],arc)
    assert w.sin()+x.sin()<1 and (w.sin()+x.sin())**2+(w.cos()-x.cos())*(w.cos()-x.cos())<1,(w,x,w.sin(),x.sin(),(w.cos()-x.cos())*(w.cos()-x.cos()))
    if arc:
        assert 2*t-y<arb('25.5')*D
    else:
        assert (t-y).cos()>(t-x).cos() and (z-x).cos()>(z-y).cos()
def subdiv(l,r,n):
    for i in range(n):
        yield l+(r-l)*arb(2*i+1,1)/(2*n)
def basic(a,wide=False):
    t=proot(a)
    x,y=polygon(a,t)
    X,Y=top(a,t)
    H=(t-a/2).cos()/(a/2).cos()
    K=(t-a/2).sin()/(a/2).cos()
    assert X<H<2*X and Y>K>0
    ta=-cross(a,t)/(2*leg(a,jet(t))[2])
    tj,aj=jet(t,ta),jet(a)
    assert (2*top(aj,tj)[0]*(tj-2*aj).cos())[1]>0
    assert t-2*a>a and 90*D-a/2>t+2*a,(a/D,t/D)
    F=leg(a,t)
    Fa=leg(jet(a.mid()),t.mid())[1]+2*leg(jet(a),t)[2]*(a-a.mid())+cross(a,t)*(t-t.mid())
    am=a.mid()
    Fm=leg(am,proot(am))
    assert 1/Fm-target(am/D-8)>abs(Fa/F**2+target(jet(a/D-8))[1]/D)*abs(a-am),('target',a/D,1/Fm-target(am/D-8))
    assert abs(t/D-pred(a/D-8))<arb('.002')
    if not wide:return
    R=old.root(a)
    v,d,w=R.entries()
    L=old.value(a,R)[0]
    e=v-a-w
    G=fun(jet(a),v,w,v+d,w,True)[1]
    assert e>0 and d>0 and v-a>17*D
    assert Fa>G,('change',a/D,G,Fa)
    if a.mid()/D>arb('8.025'):
        A,B=top(a,v)
        assert 0<e and e+d<a and d<a and w>0
        assert 2*A*(17*D).cos()>1 and v-a<17*D+a and v+2*a<90*D-a/2
        assert B>(v-d).sin()+(v-d).cos()*(d/2).tan()
    if a.mid()/D<arb('8.027'):assert y>x+2*a
def lower(a,r):
    t=proot(a)
    x,y=polygon(a,t)
    s=arb('.44') if a.mid()/D>arb('7.9') else arb('.8')
    for h in subdiv(-D*r,D*r,6):
        j=t+h
        l=y+s*h
        assert l-x>2*a,('gap',a/D,h/D,(l-x-2*a)/D)
        conditions(a,j,x,l,x,False)
        g=fun(a,jet(j),x,jet(l,s),x,False)[2]
        assert g>0,('convex',a/D,h/D,g)
def upper(a):
    t=proot(a)
    x,y=polygon(a,t)
    v,d,w=old.root(a).entries()
    left=w+2*a-d
    right=t+(x+2*a-y)/arb('.8')
    r=D*arb('.483')
    assert t-r<left<right<t+r,('split',a/D,(left-t)/D,(right-t)/D)
    for arc in [True,False]:
        assert t-r<v<t+r
        for j in subdiv(t-r,t+r,10):
            X=w if arc else x
            Y=j+d if arc else y+arb('.8')*(j-t)
            g=fun(a,jet(j),X,jet(Y,1 if arc else arb('.8')),X,arc)[2]
            assert g>0
    # negative definite Hessian on the join
    j=left.union(right)
    X=x.union(w)
    Y=X+2*a
    def second(h,k):
        return fun(a,jet(j,h),jet(X,k),jet(Y,k),jet(X,k),True)[2]
    f,g=second(1,0),second(0,1)
    h=second(1,1)-f-g
    assert f<0 and 4*f*g>h*h,('join',a/D,f,g,h)
    # convexity in the difference and feasibility
    slope=arb('.6')
    for mode in range(3):
        for j in subdiv([t-r,left,right][mode],[left,right,t+r][mode],10):
            X=[w,x.union(w),x][mode]
            Y=[j+d,X+2*a,y+arb('.8')*(j-t)][mode]
            for delta in subdiv(-r,r,10):
                p=j+delta
                q=X+slope*delta
                l=Y+slope*delta
                o=X-slope*delta
                conditions(a,p,q,l,o,mode!=2)
                g=fun(a,jet(p),jet(q,slope),jet(l,slope),jet(o,-slope),mode!=2)[2]
                assert g>0,('asym',a/D,mode,g)
if __name__=='__main__':
    a0=arb('6.682353285','0.000000005')
    assert abs(pred(a0-8)-(arb('30.13966')-arb('.14')*(a0-arb('6.6'))))<arb('.009')
    for l,h,r in [(7960,8050,0),(7250,7960,'.413'),(6850,7250,'.223'),(6680,6850,'.103')]:
        for i in range(2*l,2*h):
            a=D*arb(2*i+1,1)/4000
            basic(a,not r)
            if r:lower(a,arb(r))
            else:upper(a)
        print('checked',l,h,flush=True)
    for s in ['6.68','6.68235328','6.68235329','6.7','7','7.5','8','8.02600023','8.02600024','8.05']:
        a=arb(s)*D
        t=proot(a)
        x,y=polygon(a,t)
        H=2*top(a,t)[0]*(t-2*a).cos()-1
        f=leg(a,t)
        if s=='6.68235328':assert H<0
        if s=='6.68235329':assert H>0
        print(s,'P t x y 2P base',*[z.str(15) for z in (t/D,x/D,y/D,2*f,H)])
        if a>arb('7.96')*D:
            p=old.root(a,7)
            v,d,w=p.entries()
            g=old.value(a,p)[0]
            if s=='8.02600023':assert f<g
            if s=='8.02600024':assert f>g
            print('  A v d w 2A 2(P-A) arc',*[z.str(15) for z in (v/D,d/D,w/D,2*g,2*(f-g),(2*a+w-d-v)/D)])
