from math import *
from scipy.optimize import minimize_scalar
def cap(t,h):
 s=sin(t);c=cos(t);k=tan(t);R=1/s/c
 x=(1-R*h)/2;w=c-1+k*h;D=2*x+w
 def tangent(X,Y,sign):
    z=hypot(X,Y)
    if z<s:raise ValueError
    return atan2(X,Y)+sign*acos(s/z),sqrt(z*z-s*s)
 a,m=tangent(2*x+k*h,k*D,1)
 b,n=tangent(D+k*h,k*D-h,-1)
 return 2*(x+m+s*(b-a)+n),a,b,m,n,x,w
from scipy.optimize import brentq
def par(t):
 s=sin(t);c=cos(t);k=tan(t);r=1/k;R=k+r
 def fn(h):
    L,a,b,m,n,x,w=cap(t,h)
    return R*(.5-cos(a))+r*cos(b)-sin(b)+k*(cos(a)-cos(b))-(sin(b)-sin(a))
 last=None
 for i in range(1000):
    h=i*.0004
    try:v=fn(h)
    except ValueError:continue
    if last!=None and last>0>v:
        h=brentq(fn,h-.0004,h)
        L,a,b,m,n,x,w=cap(t,h)
        p=.5-cos(a);A=c*(cos(b)-k*(sin(b)-sin(a)))
        return h,L,a,b,m,n,x,w,p,A,2*(p+A+s*(b-a))
    last=v
if __name__=='__main__':
 for t in range(20,37):
    try:
        h,L,a,b,*v=par(radians(t))
        print(t,*[round(z,6) for z in [h,L,degrees(a),degrees(b),*v]])
    except Exception:pass
def test(t):
 import numpy as np
 h,L,a,b,m,n,x,w,p,A,W=par(t)
 s=sin(t);c=cos(t);k=tan(t);r=1/k;R=k+r;D=2*x+w
 V=x+w+(-D-k*h+1j*(h-k*D))+1j*s*np.exp(-1j*np.linspace(a,b,100))
 z=np.r_[x+w,x+1j*h,V];z=np.r_[z,-z.conj()]
 u=np.array([v+i for v in [0,pi,a,b,-a,-b] for i in [0,t,t+pi/2]])
 N=np.array([1+1j*k,-1+1j*r,-1j*R])
 # edge normal events: N down 0; top pi; side clockwise v from up corresponds N pi+v, Q t+v, P t-pi/2+v
 u=np.array([v+i for v in [0,pi,a,b,-a,-b] for i in [pi,t,t-pi/2]])
 d=(np.exp(1j*u[:,None,None])*np.conj(N[None,:,None])*z).real.max(axis=2).sum(axis=1)
 print(round(degrees(t)),d.round(4))
if __name__=='__main__':
 for j in [21,23,25,26,27,28,29,30,31,32,33]:test(radians(j))
