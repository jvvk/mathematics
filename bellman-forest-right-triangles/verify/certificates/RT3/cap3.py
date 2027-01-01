from check import *
import itertools
def fun(k,h):
    r=1/k;R=r+k;c=1/rt(1+k*k);s=k*c
    x=(1-R*h)/2;w=c-1+k*h;D=c-r*h
    X=1-r*h;Y=s-h
    m=rt(X*X+Y*Y-s*s)
    ca=(s*Y-m*X)/(X*X+Y*Y);sa=(s*X+m*Y)/(X*X+Y*Y)
    X=D+k*h;Y=s-2*h
    n=c-R*h
    cb=(s*Y+n*X)/(X*X+Y*Y);sb=(s*X-n*Y)/(X*X+Y*Y)
    p=0.5-ca if type(k)==float else -ca+conv(1)/2
    A=cb-k*(sb-sa)
    return R*p+r*A+k*(ca-cb)-sb,x,w,D,m,n,ca,sa,cb,sb,p,A
def solve(k):
    l=.25;u=.33;mid=(k.l+k.h)/(2*S)
    for i in range(41):
        m=(l+u)/2
        try:v=fun(mid,m)[0]
        except ValueError:v=-1
        if v>0:l=m
        else:u=m
    pad=(k.h-k.l)//8+100
    k0=I((k.l+k.h)//2)
    def mean(y):return fun(k0,y)[0]+fun(Jet(k,1),Jet(y))[0].d*(k-k0)
    for i in range(14):
        a=I(int(l*S)-pad);b=I(int(u*S)+pad)
        if mean(a)>0>mean(b):return I(a.l,b.l)
        pad*=2
    raise AssertionError
def verify(k,bridge=False):
    r=1/k;R=r+k;c=1/rt(1+k*k);s=k*c
    h=solve(k)
    _,x,w,D,m,n,ca,sa,cb,sb,p,A=fun(k,h)
    assert h>0 and 0<cb<ca<s and x>0 and w>0 and m>0 and n>0 and p>0 and A>0
    assert 2*sa*ca*c+(ca*ca-sa*sa)*s<0 # sin(2a+t)
    g=atan_small((sb*ca-cb*sa)/(ca*cb+sa*sb))
    L=2*(p+c*A+s*g)
    assert 0<L<1
    k0=I((k.l+k.h)//2);h0=solve(k0)
    assert h.l<=h0.l and h0.h<=h.h
    _,x0,w0,D0,m0,n0,A0,a0,B0,b0,p0,J0=fun(k0,h0)
    c0=1/rt(1+k0*k0)
    g0=atan_small((b0*A0-B0*a0)/(A0*B0+a0*b0))
    L0=2*(p0+c0*J0+k0*c0*g0)
    dh=fun(Jet(k,1),Jet(h))[0].d/(-fun(Jet(k),Jet(h,1))[0].d)
    _,_,_,_,_,_,Aj,_,Bj,_,pj,Jj=fun(Jet(k,1),Jet(h,dh))
    slope=2*(pj.d+c*Jj.d-k*c*c*c*A+c*c*c*g+s*(Aj.d/sa-Bj.d/sb))
    assert L0+(k-k0)*slope<conv(95139)/100000+39*(k-conv(662)/1000)/100
    # suffix after t
    if not bridge:assert p+A<2*s*s
    else:assert ca<s and n>0
    X=ca-cb+k*(sb-sa);Y=k*(ca-cb)-(sb-sa)
    assert Y>0 and (ca+X)*(ca+X)+(sa-Y)*(sa-Y)<1 and c+g<1
    assert k*(sb-sa)<cb
    # no down, t late, omit first group
    assert (1-p-A)*(1-p-A)+(p*k+Y+sb-sa)*(p*k+Y+sb-sa)<1
    assert k*(ca-cb)<p*k
    # escape
    points=[(x+w,0),(x,h),(-x,h),(-x-w,0)]
    def check(C,F):
        def H(X,Y):return I(max((conv(X)*a+conv(Y)*b).l for a,b in points))
        assert H(C+k*F,k*C-F)+H(-C+r*F,r*C+F)+H(-R*F,-R*C)>1,("orientation",C,F)
    for C,F in [(-1,0),(c,s),(s,-c),(-s,c)]:check(C,F)
    for side in [1,-1]:
        for kind in range(3 if side<0 else 2):
            scores=[]
            for C,F in [(ca,side*sa),(cb,side*sb)]:
                U,V=[(-C,-F),(s*C+c*F,s*F-c*C),(c*C-s*F,s*C+c*F)][kind]
                scores.append([[(X*i+Y*j).l for i,j in points] for X,Y in [(U+k*V,k*U-V),(-U+r*V,r*U+V),(-R*V,-R*U)]])
            assert any(all(sum(row[i] for row,i in zip(rows,choice))>S for rows in scores)
                       for choice in itertools.product(range(4),repeat=3)),(side,kind,k)
    return L

if __name__=="__main__":print(cover(verify,627*S//1000,66156*S//100000))
