from math import *
from scipy.optimize import root
import numpy as np
def calc(t0):
 t=radians(t0);k=tan(t);c=cos(t);s=sin(t);q=c*s
 def fun(z,ret=False):
    d,b,x,p=z
    h=(1-q*x)/(c*c)
    a=atan((3*x+k*h)/(k*x+h))
    D=c*x+s*h
    def diff(f,v,w):return f(v)-f(w)
    X=q*p+c*diff(cos,d-t,a-t)+diff(cos,a+2*t,b+2*t)
    Y=c*c*p+c*diff(sin,a-t,d-t)+diff(sin,b,a)
    if ret:
        A=-c*D+1j*s*D;B=-x*np.exp(2j*t)
        arc=lambda i,j:1j*np.exp(-1j*np.linspace(i,j,300))
        Z=np.r_[1j*h,A+arc(d,a),B+arc(a,b),x];Z=np.r_[Z,-Z.conj()]
        us=np.r_[np.arange(0,360,.05)]
        vals=np.zeros(len(us))
        for w in [q+1j*s*s,-q+1j*c*c,-1j]:vals+=(np.exp(1j*np.radians(us)[:,None])*w.conjugate()*Z).real.max(axis=1)
        print(t0,np.round([2*q*(p+b-d),*np.degrees([d,a,b]),x,p,h,90-t0-degrees(b),degrees(2*d)-90-t0,vals.min(),us[vals.argmin()]],7))
    return [D*sin(d-t)+h*cos(d)-1,2*c*x*sin(b+t)-1,X-cos(b),Y-sin(b)]
 sol=root(fun,[1,1.25,.52,.84])
 fun(sol.x,True)
if __name__=='__main__':
 for t in [0,1,3,5,8,10,12,14,15,16,17,18,19,20]:calc(t)
