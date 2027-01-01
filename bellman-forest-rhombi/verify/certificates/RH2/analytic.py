"""Arb checks for the continuous part of the proof."""
from flint import arb,arb_mat,ctx
if not __debug__:raise RuntimeError
ctx.prec=155
D=arb.pi()/180
pi2=D*90
def vec(*x):return arb_mat([[t] for t in x])
I=arb_mat([[1,0,0],[0,1,0],[0,0,1]])
def equations(a,p):
    v,d,x=p.entries()
    b=pi2-a/2
    S,C=b.sin(),b.cos()
    q=((b-v-a)/2).tan()
    l=-(1+q*q)/2
    X=C+S*q
    U=(a-d).cos()-q*(a-d).sin()
    W=2*S*x.sin()-(b-v-d).cos()
    h=(v-a-x).max(0)
    e=2*(1-h.cos())
    j=2*h.sin()
    G=vec(2*X*x.cos()-1+e,2*d.cos()-1-U,1+l*W-U-e)
    V=-l*(a-d).sin()
    R=(a-d).sin()+q*(a-d).cos()
    f=-l*(b-v-d).sin()
    J=arb_mat([[2*S*l*x.cos()+j,0,-2*X*x.sin()-j],
               [-V,-2*d.sin()-R,0],
               [-q*l*W+f-V-j,f-R,2*l*S*x.cos()+j]])
    return G,J
def pred(a,left=False):
    h=a-arb('9.63')*D
    if left or a<arb('9.1')*D:
        z=(a/D-arb('8.7'))
        m=z.min(0)**2
        return vec(*(D*t for t in [arb('28.0131')-arb('.796')*z+arb('.087')*m,
                 arb('6.9238')+arb('.65')*z-arb('.015')*z*z,
                 arb('19.24655')+arb('.303')*z-arb('.04')*m]))
    return vec(arb('27.2751')*D-arb('.794')*h,
               arb('7.5182')*D+arb('.635')*h,
               arb('19.5279')*D+arb('.303')*h)
def root(a,steps=3):
    m=pred(a.mid())
    radius=arb('.01')*D
    pads=vec(*[arb(0,(radius+abs(a-a.mid()))) for i in range(3)])
    P=m+pads
    for k in range(steps):
        G,J=equations(a,m)
        H=J.mid().inv().mid()
        K=I-H*equations(a,P)[1]
        if not k:
            assert not H.det().contains(0)
            assert all(sum(abs(t) for t in row)<1 for row in K.tolist())
        Z=m-H*G+K*(P-m)
        if not k:
            assert all(abs(t)<radius-abs(a-a.mid()) for t in (Z-m).entries()),(a/D,(Z-m)/D)
        P=Z
        m=Z.mid()
    return P
def value(a,P):
    v,d,x=P.entries()
    b=pi2-a/2
    S,C=b.sin(),b.cos()
    q=((b-v-a)/2).tan()
    X,Y=C+S*q,S-C*q
    y=v+d
    F=v-d-x+2*d.sin()+X*(2*x.sin()-y.sin())+Y*y.cos()
    h=(v-a-x).max(0)
    F-=2*(h-h.sin())
    V=1/(30*D-a/2).cos()
    return F,V
def check(a):
    p=root(a)
    v,d,x=p.entries()
    b=pi2-a/2
    S,C=b.sin(),b.cos()
    q=((b-v-a)/2).tan()
    X,Y=C+S*q,S-C*q
    y=v+d
    last=a.mid()<arb('8.1')*D
    assert arb('27.12')*D<v<(arb('28.58') if last else arb('28.55'))*D and 0<d<a
    h=(v-a-x).max(0)
    assert x+h*2<v-d and 2*X*(17*D).cos()>1 and v-a-17*D<a
    assert v-a<(arb('20.58') if last else arb('20.5'))*D
    assert x>arb('18.95')*D
    if a.mid()>arb('9.1')*D:assert x>arb('19.36')*D and v-a<x
    assert Y>((v-d).sin()+((v-d).cos()*(d/2).tan()))
    assert 2*v>a and b-v-a>a
    F,V=value(a,p)
    qa=-3*(1+q*q)/4
    Xa=(S-C*q)/2+S*qa
    Ya=-(C+S*q)/2-C*qa
    Fa=Xa*(2*x.sin()-y.sin())+Ya*y.cos()+2*(1-h.cos())
    L=-(1+q*q)/2
    W=2*S*x.sin()-(b-v-d).cos()
    Wa=-C*x.sin()-(b-v-d).sin()/2
    Ua=-(a-d).sin()-qa*(a-d).sin()-q*(a-d).cos()
    Ga=vec(2*Xa*x.cos()-2*h.sin(),-Ua,-q*qa*W+L*Wa-Ua+2*h.sin())
    J=equations(a,p)[1]
    va,da,xa=(-J.inv()*Ga).entries()
    assert va-1-xa<0
    Va=-V*(30*D-a/2).tan()/2
    assert Fa>Va and F>1
    am=a.mid()
    Fm,Vm=value(am,root(am,6))
    z=am/D-9
    B=arb('.90316755')+arb('.0028056')*z+arb('.00000415')*z*z
    Ba=(arb('.0028056')+arb('.00000830')*(a/D-9))/D
    if a.mid()<arb('9.1')*D:
        B+=arb('.000010')*(arb('8.7')-am/D).max(0)**3
        Ba-=arb('.000030')*(arb('8.7')-a/D).max(0)**2/D
    if last:
        B=arb('.90057942')+arb('.0027810')*(am/D-arb('8.075'))
        Ba=arb('.0027810')/D
    assert 1/Fm-B>abs(Fa/(F*F)+Ba)*abs(a-am),(a/D,1/Fm-B,Fa,Ba)
    low=a.mid()<arb('9.1')*D
    start,end=(arb('27.1')*D,(arb('20.58') if last else arb('20.60') if a.mid()<arb('8.6')*D else arb('20.5'))*D+a) if low else (arb('27.12')*D,arb('28.55')*D)
    assert start<v<end
    for j in range(12):
        t=start+(end-start)*(arb(2*j+1,1)/24)
        e=(t-a-x).max(0) if low else arb(0)
        r=t-d
        y=t+d
        u=t+a
        assert x<r and (not low or t-a-x<a-d) and r<arb('25.5')*D and y<u<b
        m=(2*S*x.sin()-(b-y).cos())/(b-u).sin()
        k=((u-y).cos()-2*x.sin()*u.sin())/(b-u).sin()
        assert 0<m<2*(a-d).sin() and k>0,(a/D,t/D,m,2*(a-d).sin())
        q=((b-u)/2).tan()
        l=-(1+q*q)/2
        W=2*S*x.sin()-(b-y).cos()
        U=(a-d).cos()-q*(a-d).sin()
        # second derivative of F at t with d,x held fixed
        assert -q*l*W-l*(b-y).sin()+l*(a-d).sin()-2*e.sin()>0
if __name__=='__main__':
    joint=arb('9.1')*D
    assert all(abs(t)<arb('.01')*D for t in (root(joint,6)-pred(joint,True)).entries())
    for i in range(8050,9651):
        check(arb(2*i+1,1)*D/2000)
    print('1601 parameter intervals passed')
    for s in ['8.05','8.1','8.5','8.73171960','8.73171961','9.1','9.2','9.3','9.4','9.5','9.6','9.62821864','9.62821865','9.65']:
        a=arb(s)*D
        P=root(a,7)
        F,V=value(a,P)
        v,d,x=P.entries()
        if s=='8.73171960':assert v-a>x
        if s=='8.73171961':assert v-a<x
        if s=='9.62821864':assert F<V
        if s=='9.62821865':assert F>V
        print(s,*[t.str(14) for t in [*[(t/D) for t in P.entries()],2*F,2*(F-V)]])
