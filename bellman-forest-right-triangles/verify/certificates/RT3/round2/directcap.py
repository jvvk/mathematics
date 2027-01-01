import numpy as np
from math import *
from scipy.optimize import root
def test(t0,detail=True):
 t=radians(t0);c=cos(t);s=sin(t);k=tan(t);r=1/k;R=k+r
 def eq(z,ret=False):
    g,l,a,b,p,h,D,m,n,y=z
    x=h/tan(g);W=D+x
    T=x+y*cos(l)+1j*(h-y*sin(l))
    C=W-D-k*h+1j*(h-k*D)
    X=C+1j*s*np.exp(-1j*a)-m*np.exp(-1j*a)-T
    Y=C+1j*s*np.exp(-1j*b)+n*np.exp(-1j*b)-W
    if ret:
        pts=np.r_[0,x+1j*h,T,C+1j*s*np.exp(-1j*np.linspace(a,b,100)),W]
        return pts,p+c*cos(g)+s*(b-a),h/sin(g)+y+m+s*(b-a)+n
    return [cos(b)-k*(sin(b)-sin(a)),cos(l)-cos(g)-p-cos(a),sin(l)-r*p-k*(cos(a)-cos(b))+(sin(b)-sin(a))+sin(g),sin(l)-sin(a)+k*p+r*cos(g),T.real+r*T.imag-c, T.real-x+r*h+k*T.imag-1,X.real,X.imag,Y.real,Y.imag]
 sol=root(eq,[1.268,.133,1.44,1.567,.55,.31,.3,.08,.15,.25],tol=1e-12)
 z=sol.x
 pts,W,L=eq(z,True);g,l,a,b=z[:4]
 print(t0,sol.success,round(L,7),round(W,7),np.r_[np.degrees(z[:4]),z[4:]].round(5))
 u=np.array([v+i for v in [pi,-g,l,a,b] for i in [pi,t,t-pi/2]])
 N=np.array([1+1j*k,-1+1j*r,-1j*R])
 d=(np.exp(1j*u[:,None,None])*np.conj(N[None,:,None])*pts).real.max(axis=2).sum(axis=1)
 if detail:print(d.round(6))
 return sol.x
if __name__=='__main__':
 for t in [26,27,27.5,28,28.5,29,29.4,30]:test(t)
