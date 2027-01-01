from math import *
import numpy as np
from scipy.optimize import root
def calc(t0):
 t=radians(t0);k=tan(t);c=cos(t);s=sin(t);q=c*s
 def fun(z,ret=False):
    d,a,b,A,B,x,H=z;y=x-k/(1+c)
    h=(1-q*x)/(c*c);D=c*y+s*h
    F=lambda v:cos(v+t)
    Q=(cos(B)-s*(sin(B+t)-sin(A+t))-c*(cos(d-t)-cos(a-t))-(F(a)-F(b))/c)/s
    P=(cos(b)-c*(F(A)-F(B))-(cos(H-t)-cos(A-t))/c-k*(sin(b)-sin(a)))/q
    Z=sin(B)-s*(F(A)-F(B))-c*(sin(a-t)-sin(d-t))-(sin(b+t)-sin(a+t))/c
    Y=P+c*Q-Z-s*s*P+c*(sin(B+t)-sin(A+t))+k*(cos(a)-cos(b))+(sin(A-t)-sin(H-t))/c
    L=s*s*y-c*c*x-1j*q*(x+y);M=-c*D+1j*s*D;N=-y-1j*k*(x+y)
    if ret:
        arc=lambda i,j:1j*np.exp(-1j*np.linspace(i,j,200))
        V=np.r_[1j*h,M+arc(d,a),N+arc(a,b)/c,x, -(-k*h-x+1j*k*x+arc(H,A)/c).conj(),-(L+arc(A,B)).conj(),-y]
        us=np.arange(0,360,.1);vals=np.zeros(len(us))
        for w in [q+1j*s*s,-q+1j*c*c,-1j]:vals+=(np.exp(1j*np.radians(us)[:,None])*w.conjugate()*V).real.max(axis=1)
        print(t0,np.round([q*(P+Q+B-A+(A-H)/c+a-d+(b-a)/c),*np.degrees(z[:5]),degrees(H),x,y,P,Q,Z,90+t0-degrees(d+A),vals.min(),us[vals.argmin()]],7))
    return [D*sin(d-t)+h*cos(d)-1,(y-c*D)*sin(a)/k+(x+y+c*D)*cos(a)-k*c/(1+c),
        (x+y)*sin(b+t)-1, (x+k*h)*sin(H)+(h-k*x)*cos(H)-1/c,(q*(x+y)+h)*sin(A)-(c*c*(x+y)+x)*cos(A)-k*c/(1+c),c*(x+y)*sin(B+t)-1,Y-sin(b)]
 sol=root(fun,[.95,1.03,1.25,1.05,1.26,.53,.96],tol=1e-11)
 if sol.success:fun(sol.x,True)
 else:print(t0,sol.message)
for t in [.01,.1,1,2,3,4,5,6,8,9,10,11,12,13,14,15]:calc(t)
