from bounds import *
import cap3
from near import zig
from sharp import sharp
def nvec(k,u,v):
 return [(u+k*v,k*u-v),(-u+v/k,u/k+v),(-(k+1/k)*v,-(k+1/k)*u)]
def para(k):
 a,b,L=par(k);R=k+1/k;x=1/(2*b);y=1/a;z=x+y
 c=1/rt(1+k*k);s=k*c;d=rt(1+x*x)
 for h in [1,-1]:
    for u,v in [(x/d,-h/d), (c,s),(-s,c),((x*c+s*h)/d,(x*s-c*h)/d),((x*s-c*h)/d,(-x*c-s*h)/d)]:
        ns=nvec(k,u,v)
        def mx(v):return I(max(max(t.l,-t.h) for t in v))
        assert mx([z*i for i,j in ns])+mx([x*i+h*j for i,j in ns])>z+R
def W(k):
 f=best(k)
 assert f>Q(100) and f<Q(140)
 X=rt(1+f*f)/(2+2*k*f);h=(1-2*X)/(k+1/k);H=h+X*f;B=X*H/(H+h)
 assert X>B>0 and h>0
 pts=[(-X,h),(-B,0),(0,H),(B,0),(X,h)]
 c=1/rt(1+k*k);s=k*c
 for i,(x,y) in enumerate([(-conv(1),conv(0)),(conv(1),f),(conv(1),-f),(-X,H+h),(-X,-H-h)]):
    d=rt(x*x+y*y);x=x/d;y=y/d
    for j,(u,v) in enumerate([(-x,-y),(c*x-s*y,s*x+c*y),(s*x+c*y,s*y-c*x)]):
        if j==0 and i in [0,1]:continue
        assert sum(max((a*X1+b*Y1).l for X1,Y1 in pts) for a,b in nvec(k,u,v))>S,(k,i,j)
def slope(k,f):
 R=k+1/k;d=rt(1+f*f)
 X=d/(1+k*f);Y=4/R+(f-4/R)*X
 A=(f-k)/(d*(1+k*f)*(1+k*f))
 return X*A+Y*(X+(f-4/R)*A)
def convex(k):
 assert slope(k,Q(100))<0<slope(k,Q(140))
 for i in range(100,140,10):
    assert slope(Jet(k),Jet(I(Q(i).l,Q(i+10).h),1)).d>0
def D(k):
 r=1/k;R=k+r;c=1/rt(1+k*k)
 A=(1-rt(4*c*c-r*r))/2;p=conv(1)/2-A
 assert A>0 and p>0 and k*c>conv(1)/2
 assert p*p*k*k+conv(1)/4<1
 m=I((k.l+k.h)//2)
 def F(k):
    r=1/k;c=1/rt(1+k*k)
    return 1-(1-c)*(1-rt(4*c*c-r*r))-(par(k)[-1] if m<Q(712) else val(k,Q(120)))
 assert F(m)+F(Jet(k,1)).d*(k-m)>0
def cap(k):
 L=cap3.verify(k)
 h=cap3.solve(k)
 assert cap3.fun(Jet(k),Jet(h,1))[0].d<0
 # derivative by endpoint forces or differentiation
 dh=cap3.fun(Jet(k,1),Jet(h))[0].d/(-cap3.fun(Jet(k),Jet(h,1))[0].d)
 _,_,_,_,_,_,A,a,B,b,p,J=cap3.fun(Jet(k,1),Jet(h,dh))
 c=1/rt(1+k*k)
 g=gap(A.x,a.x,B.x,b.x)
 assert 2*(p.d+c*J.d-k*c*c*c*J.x+c*c*c*g+k*c*(A.d/a.x-B.d/b.x))>par(Jet(k,1))[-1].d
 assert L<1
def compare(k):
 assert val(Jet(k,1),best(k)).d<0 and par(Jet(k,1))[-1].d>0
def zcmp(k):
 d=val(Jet(k,1),best(k)).d
 assert d>(1/rt(1+Jet(k*k,2*k)/9)).d
def sw(k,i):
 z=par(k)[-1];f=best(k)
 u=I((f.l+f.h)//2)
 w=val(k,u)+slope(k,f)/val(k,f)*(f-u)
 return [lambda:cap3.verify(k)-z,lambda:z-w,lambda:w-1/rt(1+k*k/9)][i]()
if __name__=='__main__':
 for fun,l,h in [(convex,661,970),(cap,661,663),(D,663,970),(para,661,714),(W,710,970),(zig,960,970),(compare,661,970),(zcmp,710,970),(lambda k:sharp(k,I(0,Q(12).h)),960,970)]:
    print(fun.__name__,l,h,cover(fun,Q(l).l,Q(h).h),flush=True)
 assert par(Q(710))[-1]<1/rt(1+Q(710)*Q(710)/9)
 for i,(l,h) in enumerate([(661,663),(710,714),(960,970)]):
    l*=10**6;h*=10**6
    while h-l>1:
        m=(l+h)//2
        if sw(I(m*10**6),i)>0:h=m
        else:l=m
    assert sw(I(l*10**6),i)<0<sw(I(h*10**6),i)
    print('switch',i,l,h)
