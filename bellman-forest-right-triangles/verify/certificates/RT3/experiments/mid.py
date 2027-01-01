from math import *
from scipy.optimize import root
import numpy as np
def case(t0,m):
 t=radians(t0);c=cos(t);s=sin(t);q=c*s;k=tan(t)
 def f(z,ret=False):
    x,d,w,n=z;b=pi/2-t-w;g=b+2*w
    F=x-n*np.exp(-1j*g)
    h=(1-s*(c*x+n*sin(w)))/(c*c)
    D=c*x+s*h
    M=-c*D+1j*s*D;L=-x*np.exp(2j*t)
    a=b if m>=3 else atan((3*x+k*h)/(k*x+h))
    p=(sin(a)-c*(sin(a-t)-sin(d-t)))/(c*c)
    J=2*sin(w)-s*p
    Y=c*(cos(d-t)-cos(a-t))+cos(a+2*t)-cos(b+2*t)
    R=F-(M if m>=3 else L)-1j*np.exp(-1j*b)
    if ret:
        arc=lambda i,j:1j*np.exp(-1j*np.linspace(i,j,200))
        Z=np.r_[1j*h,M+arc(d,a),F,x]
        if m<3:Z=np.r_[Z,L+arc(a,b)]
        Z=np.r_[Z,-Z.conj()]
        us=np.arange(0,360,.1);vals=np.zeros(len(us))
        for u in [q+1j*s*s,-q+1j*c*c,-1j]:vals+=(np.exp(1j*np.radians(us)[:,None])*u.conjugate()*Z).real.max(axis=1)
        print(t0,m,np.round([2*q*(p+J+b-d),x,h,p,J,n,(R*np.exp(1j*b)).real, *np.degrees([d,a,b,g]),degrees(2*d)-90-t0,vals.min(),us[vals.argmin()]],5))
    return [D*sin(d-t)+h*cos(d)-1,(R*np.exp(1j*b)).imag,q*p+2*c*J+Y-cos(b),J if m==1 else 2*c*x+n*sin(w)-1]
 sol=root(f,[.52,1,.12,.1],tol=1e-11)
 if sol.success:f(sol.x,True)
 else:print(t0,m,'fail')
for m in [1,2,3]:
 for t in [15.555,15.6,15.8,16,16.2,17,18,19,20,21,22]:case(t,m)
