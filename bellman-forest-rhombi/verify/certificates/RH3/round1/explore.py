import numpy as np
from scipy.optimize import differential_evolution,brentq
from math import *
def old(alpha):
 b=radians(90-alpha/2);S=sin(b);C=cos(b)
 def f(s):return C+S*sqrt((1-2*s*S)/(1+2*s*S))-.5/sqrt(1-s*s)
 s=.5 if f(.5)>=0 else brentq(f,0,.5)
 c=asin(s);a=b-acos(2*s*S)
 return 2*(a-c+cos(a)/S),degrees(c),degrees(a)
def cap(x,alpha,show=False):
 n=(len(x)+1)//2
 t=np.radians(x[:n]);r=np.r_[x[n:],1-sum(x[n:])]
 if min(r)<0:return 10
 p=np.r_[0,np.cumsum(r*np.exp(1j*t))];p=np.r_[p,2*p[-1].real-p[:-1].conj()[::-1]]
 z=(p[:,None]-p)[np.triu_indices(len(p),1)]
 z=np.r_[z,z*np.exp(1j*radians(alpha))];z=np.r_[z,-z]
 q=(z[:,None]-z)[np.triu_indices(len(z),1)]
 u=np.exp(-1j*np.angle(q));w=(u[:,None]*z).imag.max(1);m=w.min()
 if show:
  f=np.arange(0,90.00001,.01);w=np.ptp((p[:,None]*np.exp(-1j*np.radians(f))).real,axis=0)
  print('cap',alpha,round(2/m,9),'sides',np.round(r/m,5),'directions',np.round(x[:n],4),'bad boundaries',f[:-1][np.diff(w<m-1.e-7)])
 return 2/m
if __name__=='__main__':
 for al in (60,50,45,44,42,40,38,36,34,32,30,28,25,20,15,10,5,0):
  print('old',al,*np.round(old(al),7))
  if al==0:continue
  for n in (1,2):
   res=differential_evolution(cap,[(0,100)]*n+[(0,1)]*(n-1),args=(al,),tol=1e-9,seed=22)
   cap(res.x,al,True)
