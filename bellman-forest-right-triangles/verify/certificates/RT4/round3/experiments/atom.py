from math import *
from scipy.optimize import root
import numpy as np
def run(t0,mode):
 t=radians(t0);s=sin(t);c=cos(t);k=tan(t);r=1/k;R=r+k
 def fun(z,ret=False):
    l,a,b=z
    delta=2*t+l;C=cos(delta);S=sin(delta)
    p=2*s*sin(t+l) if mode==0 else k*S
    G=cos(l)-p-cos(a)
    J=cos(b)-k*(sin(b)-sin(a))
    Y=k*cos(a)-(1+k*k)*(sin(b)-sin(a))
    eps=pi-2*t-a
    n=s*cos(b)/(1+sin(b));H=(n+k*s)/(1+k*k) if False else (k*s-n)/(1+k*k)
    # E-Cb tangent n => H-kD = nb-sB = -n
    D=s-k*H
    m=k*D/sin(a)-s*cos(a)/sin(a)
    X=(s*sin(a)-m*cos(a)-k*H)/2
    if mode==0:
        g=acos(G);B=H/tan(g)+1j*H
        def f(q,detail=False):
            m,d,y,w=q
            V=B+d*(C+1j*S)
            T=V+y*np.exp(-1j*l)
            U=T+w*np.exp(-1j*eps)
            test=U-B+k*H+1j*k*D-(s*1j-m)*np.exp(-1j*a)
            if detail:return V,T,U
            return [T.real+r*T.imag-c,U.real-V.real+r*V.imag+k*U.imag-1,test.real,test.imag]
        m,d,y,w=root(f,[.05,.1,.3,.1]).x
        V,T,U=f([m,d,y,w],True)
        if ret:print(t0,mode,np.round([p+c*G+s*(J+b-a),degrees(l),degrees(g),degrees(a),degrees(b),J,m,d,y,w,H,90-t0-degrees(delta),degrees(g+a)+t0-180],6))
        return [sin(l)-r*p-Y+sin(g),sin(l)-sin(a)+k*p+r*G,cos(eps)-p-cos(a)]
    d=(1-2*X-R*H)/(r*S-C)
    if ret:print(t0,mode,np.round([2*(p+s*(J+b-a)),degrees(delta),degrees(a),degrees(b),J,m,d,X-d*C,H,2*(p+cos(a)),2*degrees(a)+t0-180],7))
    return [l if mode==1 else X-d*C,p+2*cos(a)-C,R*p+k*cos(a)-k*k*(sin(b)-sin(a))-sin(b)]
 sol=root(fun,[.14,1.4,1.52],tol=1e-12)
 if sol.success:fun(sol.x,True)
 else:print('failed',t0,mode)
for m in [1,2,0]:
 for t in ([25.09,25.08,25.07,25.06,25,24.5,24,23,22.5,22] if m else [27.1,27.08,27,26.9,26.8,26.7,26.6,26.5,26,25]):run(t,m)
