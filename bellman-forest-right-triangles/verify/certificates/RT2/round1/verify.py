"""Standalone exact interval certificate. Only root guesses use floats."""
from math import isqrt,sqrt
S=10**15
class I:
    def __init__(self,l,h=None):
        self.l=l; self.h=l if h is None else h
        assert self.l<=self.h
    def __repr__(self):return '[%.10f,%.10f]'%(self.l/S,self.h/S)
    def __add__(x,y):
        y=conv(y);return I(x.l+y.l,x.h+y.h)
    __radd__=__add__
    def __neg__(x):return I(-x.h,-x.l)
    def __sub__(x,y):return x+-y
    def __rsub__(x,y):return y+-x
    def __mul__(x,y):
        y=conv(y)
        a=(x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h)
        return I(min(a)//S,-(-max(a)//S))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=conv(y); assert y.l>0
        return x*I(S*S//y.h,-(-S*S//y.l))
    def __rtruediv__(x,y):return conv(y)/x
    def __gt__(x,y):return x.l>conv(y).h
    def __lt__(x,y):return x.h<conv(y).l
def conv(x):
    if isinstance(x,I):return x
    assert type(x)==int
    return I(x*S)
def root(x):
    if isinstance(x,I):return I(isqrt(S*x.l),isqrt(S*x.h)+1)
    return sqrt(x)
def sq(x):return x*x
def atan_small(x):
    assert -1<x<1
    u=x;t=x
    for i in range(1,10):
        t=-t*x*x
        u+=t/(2*i+1)
    next_term=t*x*x/21
    e=I(0,max(-next_term.l,next_term.h))
    return u+I(-e.h,e.h)
def critical(k):
    l=1/(3*k)
    return 11+3*l*l-9*(1+l*l)*root(1+l*l)
def data(k,h):
    r=1/k;R=r+k
    sa=2*h/(1+h*h);ca=(1-h*h)/(1+h*h)
    sb=(r*ca-sa)/2;cb=root(1-sb*sb)
    z=(1+(k*sb-1)/cb)/R
    X=1-r*z;y=(k-h)/R
    return z*ca-(X-2*y)*sa,sa,ca,sb,cb,z,X,y
def bracket(k):
    a=0.14;b=0.24
    for i in range(41):
        m=(a+b)/2
        if data((k.h+k.l)/(2*S),m)[0]>0:a=m
        else:b=m
    pad=10
    while True:
        l=I(int(a*S)-pad);u=I(int(b*S)+pad)
        assert l>0 and u<conv(1)/4
        if data(k,l)[0]>0 and data(k,u)[0]<0: return I(l.l,u.l)
        pad*=2
def upper(k,X,y,z):
    c=1/root(1+k*k);s=k*c
    d=root(y*y+z*z)
    assert 0<z<k*y and X>c
    assert (X-y)*(z*c+y*s)>d*s*c
    assert (X-y)*y+d*d>d*s
def arc(k):
    r=1/k;R=k+r;c=1/root(1+k*k);s=k*c
    h=bracket(k)
    _,sa,ca,sb,cb,z,X,y=data(k,h)
    assert sa>0 and ca>0 and 0<sb<s and X>2*y and k>sb
    upper(k,X,y,z)
    g=atan_small((sb*ca-cb*sa)/(ca*cb+sa*sb))/R
    q=2*sa/R
    p=cb-(2*(sb-sa)+(k-r)*(ca-cb))/R-q
    D=R*(p-q)
    assert p>q>0
    assert (p+g)/s+g/c<1 and (q+g)/c+R*g<1 and g/s<sa
    assert (p+g)/c+R*g<1 and D+g/s<2*sa
    assert sq(q+g+g/c)+sq(r*q+g/s+D)<1
    return p+q+2*g,(s*cb-c*sb)/(c*cb+s*sb)
# linear interpolation, units 1e-5. Each row gives p,q,w,T.
rows1=[(55478,20738,15018,74903),(56321,18867,16193,73282),
 (57234,16338,17904,71242),(58084,13880,19559,69306)]
rows2=[(57434,18263,16449,72987),(57792,19036,15440,73191),
 (58141,19757,14491,73309),(58929,18072,15493,72126),
 (59421,17135,15985,71115),(59479,17690,15392,70569),(59546,18249,14792,70041)]
def test(k,L,cut,j):
    r=1/k;R=k+r
    def check(arr,side,case,W):
        for i in range(len(arr)):
            x=y=0
            for l in range(i,len(arr)):
                x+=arr[l][0];y+=arr[l][1]
                if side=='+' and l<len(arr)-1 and i==0:continue
                if side=='+' and case==1 and l==len(arr)-1 and i>1:continue
                assert (x*x+y*y)*L*L<W*W,(k,case,side,i,l,L,W,root(x*x+y*y))
    d=conv(7 if j<73 else 12)/100
    assert cut>d
    arr=(rows1 if j<73 else rows2)
    n=j-(70 if j<73 else 73)
    p,q,w,T=[(a+(b-a)*(100*k-j))/100000 for a,b in zip(arr[n],arr[n+1])]
    W=p+q+w
    C=1/root(1+d*d);c=1/root(1+k*k);s=k*c
    su=(k-d)*C*c;cu=(1+k*d)*C*c
    check([(w*d*C/s,w*C/s),(p,p*r),(q,-k*q),(R*w*su,-R*w*cu),(0,-T)],'+',1,W)
    check([(p,p*k),(w*C/c,w*d*C/c),(q,-q*r),(0,T-R*p)],'-',1,W)
    p=(80260-61400*(k-conv(7)/10))/100000
    q=(11500+82000*(k-conv(7)/10))/100000
    T=(91300-89000*(k-conv(7)/10))/100000
    W=p+q
    check([(p,p*r),(q,-k*q),(0,-T)],'+',2,W)
    check([(p,p*k),(q,-q*r),(0,T-R*p)],'-',2,W)
def main():
    assert __debug__
    assert critical(conv(78497785869)/10**11)<0<critical(conv(78497785870)/10**11)
    print('critical tangent in (0.78497785869,0.78497785870)')
    for j in range(7000,7850):
        k=I(j*S//10000,(j+1)*S//10000)
        L,cut=arc(k)
        assert 0<L<1
        test(k,L,cut,j//100)
        if j%100==0:print('arc',k,L)
    for j in range(7849,10000):
        k=I(j*S//10000,(j+1)*S//10000)
        l=1/(3*k);y=1/(3*(1+l*l))
        upper(k,3*y,y,l*y)
    print('PASS 850 arc boxes, 2151 straight-piece boxes')
if __name__=='__main__':main()
