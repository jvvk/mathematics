from math import *
import numpy as np
def high(t0):
 t=radians(t0);s=sin(t);c=cos(t);k=tan(t);r=1/k;R=r+k
 X=.5/(1+(R/6)**2);h=X*R/9
 pts=np.r_[X+1j*h/2,X*2/3,1j*h,-X*2/3,-X+1j*h/2]
 a=atan(R/6)
 u=np.array([v+i for v in [pi,-a,a,atan(h/(2*X)),-atan(h/(2*X))] for i in [pi,t,t-pi/2]])
 N=np.array([1+1j*k,-1+1j*r,-1j*R])
 val=(np.exp(1j*u[:,None,None])*np.conj(N[None,:,None])*pts).real.max(axis=2).sum(axis=1)
 print(t0,cos(a),val.round(5))
for t0 in [32,33,35,37,39,41,43,45]:high(t0)
