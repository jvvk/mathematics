from math import *
import numpy as np
from scipy.optimize import minimize
def solve(a,T,show=False):
 b=90-a/2
 t=np.radians(sorted([-b,*T,b]))
 n=len(t)
 # prefixes/suffixes
 w=np.tri(n)
 W=np.r_[w,1-w[:-1]]
 Z=W*np.exp(1j*t)
 G=(Z[:,:,None]*Z[:,None,:].conj()).real
 obj=lambda r:-r.sum()
 res=minimize(obj,np.ones(n)/n,jac=lambda r:-np.ones(n),bounds=[(0,None)]*n,method='SLSQP',constraints={'type':'ineq','fun':lambda r:1-r@(G@r).T,'jac':lambda r:-2*(G@r)},tol=1e-12)
 if show:print(a,T,np.round(res.x,4),np.round(abs(Z@res.x),4),-res.fun-2/cos(radians(30-a/2)))
 return -res.fun-2/cos(radians(30-a/2))
if __name__=='__main__':
 for a in [30,28,25,20,15,10]:
  l=30-a/2;p=30+a/2
  for T in [[30],[l],[p],[l,p],[l-1,p-1],[-l,p],[-p,p],[-p,30],[-l,30],[-l,l-1,p-1],[-l-1,-p-1,l-1,p-1]]:
   solve(a,T,True)
