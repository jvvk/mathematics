from round1.verify import I,S,conv,root,atan_small
from math import sqrt
from scipy.optimize import brentq
import numpy as np
assert __debug__
# first divided differences (also ordinary jets)
class Jet:
    def __init__(self,x,d=0,o=None):
        self.x=x; self.d=d; self.o=x if o is None else o
    def __add__(a,b):
        b=jet(b);return Jet(a.x+b.x,a.d+b.d,a.o+b.o)
    __radd__=__add__
    def __neg__(a):return Jet(-a.x,-a.d,-a.o)
    def __sub__(a,b):return a+-b
    def __rsub__(a,b):return b+-a
    def __mul__(a,b):
        b=jet(b);return Jet(a.x*b.x,a.d*b.x+a.o*b.d,a.o*b.o)
    __rmul__=__mul__
    def __truediv__(a,b):
        b=jet(b); return Jet(a.x/b.x,(a.d-a.o/b.o*b.d)/b.x,a.o/b.o)
    def __rtruediv__(a,b):return jet(b)/a
def jet(a):return a if isinstance(a,Jet) else Jet(a)
def rt(u):
    if isinstance(u,Jet):
        x=rt(u.x);o=rt(u.o)
        return Jet(x,u.d/(x+o),o)
    return root(u)
def ang(x,y,r,sg):
    # x sin + y cos = r, sign of x cos - y sin
    D=x*x+y*y;v=sg*rt(D-r*r)
    return (r*y+v*x)/D,(r*x-v*y)/D
def xyz(k,x,mode,check=False):
    zero=mode=='D0'
    if zero:
        k=Jet(k,1,k*0);x=Jet(x)
    c=1/rt(1+k*k);s=k*c;q=c*s
    y=x if mode=='S' else x-k/(1+c)
    h=(1-q*x)/(c*c);D=c*y+s*h
    # M,N right; L,U left
    L=(s*s*y-c*c*x,-q*(x+y));U=(-k*h-x,k*x)
    M=(-c*D,s*D);N=(-y,-k*(x+y))
    cd,sd=ang(c*D,h-s*D,1,-1)
    cB,sB=ang(c*c*(x+y),q*(x+y),1,1)
    if mode=='S':
        ca,sa=ang(k*x+h,-3*x-k*h,0,1)
        cb,sb=cB,sB
        cA,sA,cH,sH=ca,sa,cd,sd
    else:
        ca,sa=ang(c*c*h-q*y,-x-y-c*D,-k*c/(1+c),1)
        cb,sb=ang(c*(x+y),s*(x+y),1,1)
        if zero:
            cH,sH=ang(x+k*h,h-k*x,1/c,-1)
            cA,sA=ang(q*(x+y)+h,-c*c*(x+y)-x,k*c/(1+c),1)
        else:
            cH,sH=cA,sA=ang(-L[0],h-L[1],1,-1)
    am=sa*c-ca*s;dm=sd*c-cd*s;ma=ca*c+sa*s;md=cd*c+sd*s
    bp=sb*c+cb*s;ap=sa*c+ca*s;pb=cb*c-sb*s;pa=ca*c-sa*s
    pA=cA*c-sA*s;pB=cB*c-sB*s;Ap=sA*c+cA*s;Bp=sB*c+cB*s
    if mode=='S':
        P=(sa-c*(am-dm))/(c*c)
        residual=q*P+c*(md-ma)+c*(pa-pb)-s*(ap-bp)-cb
        Q=0;Z=P
    else:
        R1=cb-c*(pA-pB)-((cH*c+sH*s)-(cA*c+sA*s))/c-k*(sb-sa)
        R2=cB-s*(Bp-Ap)-c*(md-ma)-(pa-pb)/c
        Z=sB-s*(pA-pB)-c*(am-dm)-(bp-ap)/c
        W=sb+Z-c*(Bp-Ap)-k*(ca-cb)-((sA*c-cA*s)-(sH*c-cH*s))/c
        # c^2 P + c Q = W ; c P-Q = diff
        diff=(R1-R2).d/c.x if zero else (R1-R2)/s
        if zero:
            P=(W.x/c.x+diff)/(2*c.x);Q=(W.x/c.x-diff)/2
            residual=R1.x+R2.x-k.x*W.x
        else:
            P=(W/c+diff)/(2*c);Q=(W/c-diff)/2
            residual=R1+R2-k*W
    if not check:return residual
    if zero:
        def val(v):return v.x if isinstance(v,Jet) else v
        c,s,k,x,y,q,h,D,Z,cd,sd,ca,sa,cb,sb,cA,sA,cH,sH,cB,sB=map(val,(c,s,k,x,y,q,h,D,Z,cd,sd,ca,sa,cb,sb,cA,sA,cH,sH,cB,sB))
        L,U,M,N=[tuple(map(val,v)) for v in [L,U,M,N]]
    return locals()
def bracket(k,mode,fn=xyz):
    mid=(k.l+k.h)/(2*S)
    def solve(t):
        a=.522-.08*t+.3*t*t if mode=='S' else .522+.14*t+.38*t*t
        for _ in range(12):
            f=fn(t,a,mode)
            if abs(f)<1e-11:break
            a-=f*1.e-7/(fn(t,a+1.e-7,mode)-f)
        return a
    x=solve(mid)
    pad=100+(k.h-k.l)//8
    for _ in range(16):
        a=I(round(S*x)-pad);b=I(round(S*x)+pad)
        f=fn(k,a,mode);g=fn(k,b,mode)
        if f<0<g or f>0>g:return I(a.l,b.h)
        pad*=2
    raise AssertionError(('bracket',k,mode))
def cover(fun,l,u,minimum=100000):
    try:fun(I(l,u));return 1
    except (ValueError,AssertionError,ZeroDivisionError) as e:
        if u-l<=minimum:print('failure',l,u);raise
        m=(l+u)//2
        return cover(fun,l,m,minimum)+cover(fun,m,u,minimum)
def gap(C,S,D,T):
    return atan_small((C*T-S*D)/(C*D+S*T))
def verify(k,mode,bridge=False):
    x=bracket(k,mode)
    z=xyz(k,x,mode,True)
    c,s,y,q,h,D,Z,cd,sd,ca,sa,cb,sb,cA,sA,cH,sH,cB,sB,P,Q=[z[v] for v in 'c s y q h D Z cd sd ca sa cb sb cA sA cH sH cB sB P Q'.split()]
    sym=mode=='S'
    assert P>0 and (sym or Q>0)
    assert 0<Z<1 and (sym or 0<P+c*Q-Z<1)
    assert x>0 and y>0 and h>0 and cd>ca>cb>s and cA>cB>s
    assert min(sd.l,sa.l,sb.l,sH.l,sA.l,sB.l)>0 and cH>0
    if mode=='D0' and not bridge:assert cH>cA
    if bridge:assert cH>cB and sH>s and sd>s
    assert sd*sH-cd*cH>k*(sd*cH+cd*sH)
    if mode!='D1':assert 2*(c*(sd*sH-cd*cH)-s*(sd*cH+cd*sH))>s*gap(cd,sd,ca,sa)+k*gap(cH,sH,cA,sA)
    # upper bound checks
    assert c*(x+y)>1
    if sym:
        assert 2*x*sd>1/(c*(1+c))
        assert (x+k*h)*sd+(h-k*x)*cb>1/(c*(1+c))
        assert h>k*x
    else:
        assert c*c*h-q*y>0
        if mode=='D1' and not bridge:
            assert (q*(x+y)+h)*sA-(c*c*(x+y)+x)*cA>k*c/(1+c)
    # last gap, w=atan(3/5) from up for Q
    assert 5*sH>3*cH and k*3<1
    # u=t-w: P=(s cos w,s sin w), Q=(-c sin w,c cos w), N=(sin(w-t),-cos(w-t))
    assert 3*s*h+5*c*h+(3*c-5*s)*x>rt(conv(34))
    assert 5*s*x+5*c*h+(3*c-5*s)*x>rt(conv(34))
    # lower
    if sym:
        assert cd+q*P+s*((sa*c-ca*s)-(sd*c-cd*s))<1
        assert s*P<2*(cb*c-sb*s)
        up=s*s*P+s*(cd*c+sd*s-ca*c-sa*s)+sb-sd
        neg=sb-c*c*P
        assert 0<neg<1 and 0<up<1 and ca>0
        hor=cd+s*(sa*c-ca*s-sd*c+cd*s)
        assert hor*hor+up*up<1 and hor*hor+neg*neg<1
        L=2*(P+gap(cd,sd,cb,sb))
    else:
        X=cH+q*P+s*(sa*c-ca*s-sd*c+cd*s)
        V=c*c*P-sH+s*(cd*c+sd*s-ca*c-sa*s)
        assert X*X+V*V<1
        assert s*P<2*(cb*c-sb*s)
        up=s*s*P+sb-sd+k*(cH-cA)
        neg=sb-(P+c*Q-Z)+s*s*P
        hor=cd+k*(sA-sH)
        assert hor*hor+up*up<1 and hor*hor+neg*neg<1
        hor=cH+s*(sa*c-ca*s-sd*c+cd*s)+k*(sA-sH)
        up=sB-sH+s*(cd*c+sd*s-ca*c-sa*s)+k*(cH-cA)
        neg=sB-Z
        assert hor*hor+up*up<1 and hor*hor+neg*neg<1
        L=P+Q+gap(cd,sd,ca,sa)+gap(ca,sa,cb,sb)/c+gap(cA,sA,cB,sB)+gap(cH,sH,cA,sA)/c
    assert L<conv(23)/10 and q*L<1
    return L
if __name__=='__main__':
 for mode,lo,hi in [('S',0,278),('D0',0,55),('D1',56,232)]:
    for j in range(lo,hi,10):
        print(mode,j,cover(lambda k:verify(k,mode),j*S//1000,min(j+10,hi)*S//1000),flush=True)
