from poly import *
from scipy.optimize import minimize
import numpy as np
def solve(a,x,T,show=0):
 t=np.radians(sorted(T+[90-a/2]));n=len(t)
 A=np.array([np.cos(t),np.sin(t)])
 W=np.tri(n)*np.exp(1j*t)
 r=np.array([sin(x),cos(x)])
 B=1j*u(x)
 res=minimize(lambda r:-r.sum(),np.full(n,.01),jac=lambda r:-np.ones(n),bounds=[(0,None)]*n,method='SLSQP',constraints=[{'type':'ineq','fun':lambda r:1-abs(B-W@r)**2,'jac':lambda r:2*((B-W@r).conjugate()[:,None]*W).real},{'type':'eq','fun':lambda z:A@z-r,'jac':lambda z:A}],tol=1e-12)
 if show:print(T,res.success,res.x)
 return -res.fun if res.success else -1
if __name__=='__main__':
 for aa in [8.05,8,7.8,7.5,7,6.8,6.65,6.5]:
  a=aa*D;t,x,y,f=opt(a)
  print(aa,t/D)
  for j in np.arange(25,36,.5):
   print(j,round(1e6*(solve(aa,x,[j-aa,j,j+aa])-f/2),1),end=';')
  print()
