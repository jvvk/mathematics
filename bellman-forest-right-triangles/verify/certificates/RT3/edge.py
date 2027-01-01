from check import *
from reflect import fun,assess,enc
from itertools import product
def form(k):
    c=1/rt(1+k*k);s=k*c;r=1/k
    C=c*c-s*s;S2=2*s*c
    # sin b + k cos b = sin 2t + k/2
    v=c*(S2+k/2);u=rt(1-v*v)
    sb=v*c+u*s;cb=v*s-u*c
    # cos a - k sin a = cos b - k sin b +1/2 -2s^2
    q=c*(cb-k*sb+Jet(conv(1))/2-2*s*s);z=rt(1-q*q)
    ca=q*c+z*s;sa=z*c-q*s
    # P*h - Q*d = e, U*h - V*d = f
    P=r*sa+ca;Q=C*(sa+k*ca);e=sa+s*ca-s
    U=(r-k)*sb+2*cb;V=(C-k*S2)*sb+(k*C+S2)*cb;f=c*sb+s*cb-s
    den=Q*U-P*V
    h=(Q*f-V*e)/den;d=(P*f-U*e)/den
    return d,h,ca,sa,cb,sb
def checksl(k,skip=False):
    r=1/k;R=k+r;c=1/root(1+k*k);s=k*c
    arr=form(Jet(k,1));d,h,ca,sa,cb,sb=[v.x for v in arr]
    assert d>0
    C=c*c-s*s;F=2*c*s
    x=(1-R*h-d*(C-k*F))/2;w=c-r*h-2*x
    X=x+d*C;H=h-d*F;D=X+x+w
    m=-(2*X+k*H)*ca+k*D*sa
    n=(D+k*H)*cb-(k*D-H)*sb
    p=conv(1)/2-ca;A=cb-k*(sb-sa)
    assert H>0 and h>0 and 0<cb<ca<s and x>0 and w>0 and m>0 and n>0 and p>0
    if not skip:assert A>0
    assert 2*sa*ca*c+(ca*ca-sa*sa)*s<0
    g=atan_small((sb*ca-cb*sa)/(ca*cb+sa*sb))
    L=2*(p+c*A+s*g)
    assert 0<L<1
    assert L<conv(218)/100*s*c
    xx=ca-cb+k*(sb-sa);Y=k*(ca-cb)-(sb-sa)
    assert Y>0 and (ca+xx)*(ca+xx)+(sa-Y)*(sa-Y)<1 and c+g/2<1
    assert (1-p-A)*(1-p-A)+(p*k+Y+sb-sa)*(p*k+Y+sb-sa)<1
    assert k*(ca-cb)<p*k
    pts=[(x+w,0),(x,h),(-x,h),(-x-w,0),(X,H),(-X,H)]
    def check(U,V):
        def score(Z,Y):return max((conv(Z)*i+conv(Y)*j).l for i,j in pts)
        assert score(U+k*V,k*U-V)+score(-U+r*V,r*U+V)+score(-R*V,-R*U)>S
    for U,V in [(-1,0),(c,s),(s,-c),(-s,c)]:check(U,V)
    for side in [1,-1]:
        check(-C,-side*F)
        check(c*C-s*side*F,s*C+c*side*F)
        check(s*C+c*side*F,s*side*F-c*C)
        for kind in range(3 if side<0 else 2):
            scores=[]
            for G,J in [(ca,side*sa),(cb,side*sb)]:
                U,V=[(-G,-J),(s*G+c*J,s*J-c*G),(c*G-s*J,s*G+c*J)][kind]
                scores.append([[(X1*i+Y1*j).l for i,j in pts] for X1,Y1 in [(U+k*V,k*U-V),(-U+r*V,r*U+V),(-R*V,-R*U)]])
            assert any(all(sum(row[i] for row,i in zip(rows,choice))>S for rows in scores)
                       for choice in product(range(6),repeat=3)),(side,kind,k)
    return L
def edge():
    k=I(46821319246*10**4,46821319247*10**4)
    checksl(k,True)
    assess(k,7,['J'])
    box,v,dx=enc(k,7,True)
    assert fun(Jet(k,1),[Jet(v[0],dx[0])],7,True)['J'].d<0
    def mass(t):
        a=form(Jet(t,1))
        _,_,ca,sa,cb,sb=a
        return cb-Jet(t,1)*(sb-sa)
    assert mass(k).d>0
    for i in [k.l,k.h]:
        j=I(i)
        a=enc(j,7)
        assert box[0].l<a[0].l and a[0].h<box[0].h
        f=1 if i==k.h else -1
        assert mass(j).x*f>0 and fun(j,a,7,True)['J']*f<0
    print('corner',k.l,k.h)
    print(cover(lambda k:assess(k,7),46821319*10**7,k.l,10))
    print(cover(checksl,k.h,46822*10**10,10))
if __name__=='__main__':edge()
