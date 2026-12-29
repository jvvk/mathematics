from math import *
H=pi/3
def test(a,b,c,t,u=.5):
    r,s,l=[2*cos(H+i) for i in (a,b,c)]
    f=lambda r,s:acos((r*r+s*s-1)/(2*r*s))
    if min(r,s)+l<=1:return
    x=pi+a+b+t
    D=2*pi-x-f(r,l)-f(s,l)
    if D< -1e-12: return
    y=f(r,l)+u*D
    X=s*cos(x)-r
    Y=s*sin(x)
    q=sqrt(max(0,1/(X*X+Y*Y)-.25))
    U,V=r+X/2+q*Y,Y/2-q*X
    print('%5.3g %5.3g %5.3g %5.3g   slack %5.3f vertex %5.3f ang %6.3f c.dist %5.3f'%(a,b,c,t,D,hypot(U,V),atan2(V,U),hypot(U-l*cos(y),V+l*sin(y))))
for a,b in [(0,0),(.01,.01),(.1,0),(.1,.1),(.2,.2),(.4,0)]:
    for c in [0,.1,.2,.3,.4,.5]:
        for t in [0,.25,.5]:test(a,b,c,t)
