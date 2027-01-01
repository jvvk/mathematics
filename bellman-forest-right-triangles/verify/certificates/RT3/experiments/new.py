from math import *
import numpy as np
from scipy.optimize import root
def sample(t0,both=False):
 t=radians(t0);c=cos(t);s=sin(t);k=tan(t);r=1/k;R=k+r
 def eq(z,ret=False):
    g,l,a,b,h,D,m,n,y,d=z
    delta=2*t+l
    p=k*sin(delta) if both else 2*s*sin(t+l)
    x=(h-d*sin(delta))/tan(g)+d*cos(delta)
    V=x+1j*h
    B=V-d*np.exp(1j*delta)
    T=V+y*np.exp(-1j*l)
    E=B.real+D
    C=B-k*B.imag-1j*k*D
    X=C+1j*s*np.exp(-1j*a)-m*np.exp(-1j*a)-T
    Y=C+1j*s*np.exp(-1j*b)+n*np.exp(-1j*b)-E
    if both:
        V=1j*h
        B=V-d*np.exp(1j*delta)
        T=-B.conjugate()
        E=D+B.real
        C=B-k*B.imag-1j*k*D
        X=C+1j*s*np.exp(-1j*a)-m*np.exp(-1j*a)-T
        Y=C+1j*s*np.exp(-1j*b)+n*np.exp(-1j*b)-E
    if ret:
        pts=np.r_[0,V,B,T,C+1j*s*np.exp(-1j*np.linspace(a,b,100)),E]
        if both:pts=np.r_[pts[1:],-pts[1:].conj()]
        u=np.array([v+i for v in ([pi,-delta,delta,a,b,-a,-b] if both else [pi,-g,-delta,l,a,b]) for i in [pi,t,t-pi/2]])
        N=np.array([1+1j*k,-1+1j*r,-1j*R])
        val=(np.exp(1j*u[:,None,None])*np.conj(N[None,:,None])*pts).real.max(axis=2).sum(axis=1)
        L=(p+s*(b-a))*2 if both else p+c*cos(g)+s*(b-a)
        print(t0,both,round(L,7),np.round(np.r_[degrees(delta),degrees(g),degrees(a),degrees(b),m,n,d,p,2*(p+cos(a)),hypot(p+cos(a),p*k-sin(a)),180-t0-degrees(delta+b)],6),val.min())
        return
    common=[cos(b)-k*(sin(b)-sin(a)),T.real-V.real+r*h+k*T.imag-1,X.real,X.imag,Y.real,Y.imag]
    if both:
        return common+[g,y,cos(delta)-p-2*cos(a),sin(delta)-r*p] if False else common+[g,y,(p+2*cos(a))-cos(delta),R*p+k*(cos(a)-cos(b))-sin(b)]
    return common+[cos(l)-cos(g)-p-cos(a),sin(l)-r*p-k*(cos(a)-cos(b))+(sin(b)-sin(a))+sin(g),sin(l)-sin(a)+k*p+r*cos(g),T.real+r*T.imag-c]
 sol=root(eq,[1.26,.133,1.44,1.567,.31,.3,.08,.15,.25,.01],tol=1e-12)
 if sol.success:eq(sol.x,True)
 else:print(t0,'failed')
for b in [True,False]:
 for t0 in ([25.1,25,24,23,22,21,20,19,18,17] if b else [27.49,27,26.5,26,25.5,25,24,23]):sample(t0,b)
