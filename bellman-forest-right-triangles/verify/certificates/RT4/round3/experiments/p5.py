from math import *
from scipy.optimize import root
import numpy as np
def case(t0,m):
 t=radians(t0);c=cos(t);s=sin(t);q=c*s;k=tan(t)
 def f(z,ret=False):
    x,d,w,n,g=z;b=pi/2-t-w
    F=x-n*np.exp(-1j*g)
    h=(1-s*(c*x+-n*cos(g+t)))/(c*c)
    X=F.real;H=F.imag;D=c*x+s*H
    M=-c*D-s*s*X+1j*(s*D-q*X);L=-x*np.exp(2j*t)
    a=b if m>=3 else atan((3*x+k*h)/(k*x+h))
    p=(sin(a)+s*(cos(d-t)-cos(a-t))-c*(sin(a-t)-sin(d-t)))/(c*c)
    J=(cos(b)-q*p-s*(sin(a-t)-sin(d-t))-c*(cos(d-t)-cos(a-t)))/(2*c)
    Y=s*(sin(a-t)-sin(d-t))+c*(cos(d-t)-cos(a-t))+cos(a+2*t)-cos(b+2*t)
    R=F-(M if m>=3 else L)-1j*np.exp(-1j*b)
    if ret:
        arc=lambda i,j:1j*np.exp(-1j*np.linspace(i,j,200))
        Z=np.r_[1j*h,M+arc(d,a),F,x]
        if m<3:Z=np.r_[Z,L+arc(a,b)]
        Z=np.r_[Z,-Z.conj()]
        us=np.arange(0,360,.1);vals=np.zeros(len(us))
        for u in [q+1j*s*s,-q+1j*c*c,-1j]:vals+=(np.exp(1j*np.radians(us)[:,None])*u.conjugate()*Z).real.max(axis=1)
        print(t0,m,np.round([2*q*(p+J+b-d),2*q*(n+b-d+abs(R)+abs(M+1j*np.exp(-1j*d)-1j*h)),x,h,p,J,n,(R*np.exp(1j*b)).real, *np.degrees([d,a,b,g]),degrees(2*d)-90-t0,vals.min(),us[vals.argmin()]],5))
    return [-M.real*sin(d)+(h-M.imag)*cos(d)-1,(R*np.exp(1j*b)).imag,cos(g)-c*(J+cos(d-t)-cos(b-t)),sin(g)-p-s*J-c*(sin(b-t)-sin(d-t)),J if m==1 else 2*c*x+-n*cos(g+t)-1]
 sol=root(f,[.52,.93,.21,.18,1.43],tol=1e-11)
 if sol.success:f(sol.x,True)
 else:print(t0,m,'fail')
for m in [4]:
 for t in [22.09,22.1,22.11,22.12,22.13,22.14]:case(t,m)
