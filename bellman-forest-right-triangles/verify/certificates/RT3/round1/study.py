"""Experimental four-atom ansatz. Negative weights and infeasible intervals are allowed in the search."""
import numpy as np
from scipy.optimize import minimize_scalar
def calc(t,F=None):
 s,c=np.sin(np.radians(t)),np.cos(np.radians(t))
 r,k=c/s,s/c
 def get(f):
    P=1-f
    X=P+f/2/c; U=P+f/c; Z=r*P+f/s
    if Z*Z<3*(U*U-X*X):return 100.,0,0,0,0
    Y=(2*Z-np.sqrt(Z*Z-3*(U*U-X*X)))/3
    K=np.hypot(X,Y)
    return K,X,Y,U,Z-2*Y
 f=minimize_scalar(lambda f:get(f)[0],bounds=(0,1),method='bounded').x if F is None else F
 K,X,Y,U,V=get(f)
 P=1-f;p=(Y+k*P)/(r+k);q=P-p;a=f/2;T=a/s+(r+k)*q
 plus=np.array([p*(1+1j*r),a/c,q*(1-1j*k),a/c-1j*a/s,-1j*T])
 minus=np.array([a/c+1j*a/s,p*(1+1j*k),a/c,q*(1-1j*r),-1j*((r+k)*(p-q))])
 return 1/K, f, p,q, np.degrees(np.arctan(Y/X)),np.degrees(np.arctan(V/U)),plus/K,minus/K
def bad(z):
 return [(i,j,round(float(abs(sum(z[i:j+1]))),4)) for i in range(len(z)) for j in range(i,len(z)) if abs(sum(z[i:j+1]))>1+1e-8]
if __name__=='__main__':
 for t in [29,29.35,29.4,29.5,30,30.1,31,32,33,34,35,36,37,38]:
    pars=calc(t)
    if pars[1]<1e-4:pars=calc(t,0)
    print(t,np.round(pars[:6],6),bad(pars[-2]),bad(pars[-1]))
