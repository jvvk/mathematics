"""Bounds and strip limit, using radians internally."""
from flint import arb,arb_series,ctx
if not __debug__:raise RuntimeError
ctx.prec=140
ctx.cap=2
D=arb.pi()/180
def data(t,x):
    b=90*D-t/2
    a=b-(2*x.sin()*b.sin()).acos()
    F=2*(b.cos()+b.sin()*((b-a)/2).tan())*x.cos()-1
    return F,a,2*(a-x+a.cos()/b.sin())
def strip(t,n=100):
    assert data(t,16*D)[0]>0 and data(t,21*D)[0]<0
    out=[]
    for up in [False,True]:
        l,r=16*D,21*D
        for i in range(n):
            m=(l+r)/2
            z=data(t,m)[0]
            if (not up and z>0) or (up and not z<0):l=m
            else:r=m
        out.append(r if up else l)
    x=out[0].union(out[1])
    _,a,U=data(t,x)
    return x,a,U
def polygon(t):
    b=-t/2+90*D
    v=34*D-7*t/10
    q=((b-v-t)/2).tan()
    X=b.cos()+q*b.sin()
    Y=b.sin()-q*b.cos()
    x=(1/(2*X)).acos()
    r=x.tan()+((v-x)/2).tan()
    W=2*(r+((X-r*x.sin())**2+(Y-r*x.cos())**2).sqrt())
    return x,v,W,W-2/(30*D-t/2).cos()
if __name__=='__main__':
    for i in range(810):
        t=arb(2*i+1,1)*D/200
        x,a,U=strip(t,14)
        assert a>x+t and a<38*D
        X,v,W,gap=polygon(arb_series([t,1]))
        assert X[0]>0 and X[0]<v[0] and gap[1]>0
    assert polygon(81*D/10)[3]<0
    print('810 intervals passed')
    x,a,U=strip(arb(0))
    print('strip x,a,U, (a-x)/12:',*[k.str(18) for k in [x,a,U,(a-x)/12]])
    X=1/(2*x.cos())
    xp=1/(2*X*(x.tan()+2*x.cos()/a.cos()**2))
    print('M linear, quadratic:',(2*x.sin()-1).str(18),(x.cos()*xp-X*x.sin()/2-(a-x)/12).str(18))
    for t in [1,5,9,arb('9.62')]:
        print('initial',t,strip(D*t)[2].str(12),(2/((30-t/2)*D).cos()).str(12))
    for s in ['.01','.1','.5','1','3','5','7','8']:
        t=arb(s)*D
        h=t/2
        x,a,U=strip(t)
        L=a-x
        B=U*h.cos()
        if L>8*t:B=B.max(U-2*L*(1-h.sin()/h)-arb(32)*t**3/3)
        n=int(((L/t-1)/2).floor().unique_fmpz())
        W=U+2*(2*h.tan()+4*n*h.sin()-(2*n+1)*t)
        W=W.min(U-2*(n+1)*(t-2*h.sin())).min(polygon(t)[2])
        print(s,B.str(15),W.str(15))
