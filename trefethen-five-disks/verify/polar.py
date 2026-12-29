"""Check the experimental circle formulas against 1-D radial integration."""
from math import sin,cos,acos,asin,atan2,hypot,pi,sqrt
from random import Random
from scipy.integrate import quad
rng=Random(147)
H=pi/3
def f(r,s): return acos((r*r+s*s-1)/(2*r*s))
def A(r): return pi-2*acos(r/2)+r*sqrt(1-r*r/4)
def F(r,s,x):
    d=sqrt(r*r+s*s-2*r*s*cos(x))
    return (A(r)+A(s)-r*s*sin(x))/2-asin(d/2)-d*sqrt(4-d*d)/4
def polar(a,b,x,c=0,y=0):
    points=[(a,0),(b,x)]
    if c: points.append((c,-y))
    lo,hi=acos(a/2),x-acos(b/2)
    if hi<=lo: return 0
    cuts=[lo,hi]
    for i,(r,t) in enumerate(points):
        for s,u in points[:i]:
            dx,dy=s*cos(u)-r*cos(t),s*sin(u)-r*sin(t)
            q=sqrt(1/(dx*dx+dy*dy)-.25)
            for sign in (1,-1):
                ang=atan2(r*sin(t)+dy/2+sign*q*dx,r*cos(t)+dx/2-sign*q*dy)%(2*pi)
                if lo<ang<hi: cuts.append(ang)
    def integrand(t):
        R=max(r*cos(t-u)+sqrt(max(0,1-(r*sin(t-u))**2)) for r,u in points)
        return max(0,1-R*R)/2
    return quad(integrand,lo,hi,points=cuts,epsabs=1.e-12,epsrel=1.e-12)[0]
err=[0.,0.,0.]
count=0
for _ in range(3000):
    ha,hb,hc=[H+rng.random()**2*H/2 for _ in range(3)]
    if ha+hb+hc>3.5*H:continue
    a,b,c=[2*cos(h) for h in (ha,hb,hc)]
    D=5*H-ha-hb-f(a,c)-f(b,c)
    if D<=0:continue
    x=ha+hb+H+D*rng.random()
    y=f(a,c)+(5*H-ha-hb-f(a,c)-f(b,c)-(x-ha-hb-H))*rng.random()
    z=2*pi-x-y
    dx=b*cos(x)-a
    dy=b*sin(x)
    q=sqrt(1/(dx*dx+dy*dy)-.25)
    active=hypot(a+dx/2+q*dy-c*cos(y),dy/2-q*dx+c*sin(y))<1
    area=F(a,c,2*pi-y)+F(b,c,2*pi-z)-A(c) if active else F(a,b,x)
    count+=active
    for i,(v,w) in enumerate([(area,polar(a,b,x,c,y)),(F(a,c,2*pi-y),polar(a,c,2*pi-y)),(F(a,1,x-hb),polar(a,1,x-hb))]):
        err[i]=max(err[i],abs(v-w))
print('third center active',count,'max absolute differences',err)
