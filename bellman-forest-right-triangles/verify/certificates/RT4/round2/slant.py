from math import *
import numpy as np
from scipy.optimize import root
def slant(t):
 s=sin(t);c=cos(t);k=tan(t);r=1/k;R=k+r;C=cos(2*t);S=sin(2*t)
 def fun(z,ret=False):
    a,b,h,d=z
    p=.5-cos(a);A=cos(b)-k*(sin(b)-sin(a))
    x=(1-R*h-d*(C-k*S))/2;w=c-r*h-2*x
    X=x+d*C;H=h-d*S;D=X+x+w
    m=-(2*X+k*H)*cos(a)+k*D*sin(a)
    n=(D+k*H)*cos(b)-(k*D-H)*sin(b)
    if ret:
        L=2*(x+d+m+n+s*(b-a))
        W=2*(p+c*A+s*(b-a))
        V=np.r_[x+1j*h,X+1j*H,x+w,-X-k*H+1j*(H-k*D)+1j*s*np.exp(-1j*np.linspace(a,b,200))]
        V=np.r_[V,-V.conj()]
        u=np.array([v+i for v in [0,pi,2*t,-2*t,a,b,-a,-b] for i in [pi,t,t-pi/2]])
        N=np.array([1+1j*k,-1+1j*r,-1j*R])
        vals=(np.exp(1j*u[:,None,None])*np.conj(N[None,:,None])*V).real.max(axis=2).sum(axis=1)
        return np.round([degrees(t),degrees(a),degrees(b),h,d,m,n,L,W,p,A],6),vals.round(5)
    return [p+A-2*s*s,R*p+r*A+k*(cos(a)-cos(b))-sin(b),
        (2*X+k*H)*sin(a)+k*D*cos(a)-s,(D+k*H)*sin(b)+(k*D-H)*cos(b)-s]
 sol=root(fun,[1.37,1.47,.28,.01],tol=1e-12)
 return fun(sol.x,True)
if __name__=='__main__':
 for u in [26.4,26,25.5,25,24.5,24,23,22,21,20]:
    z,v=slant(radians(u));print(z);print(v)
