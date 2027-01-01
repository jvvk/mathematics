from probe import *
import numpy as np
from scipy.optimize import minimize
import sys
sys.path.insert(0,'round1/discovery')
from dual import solve
def triples(a,t,w,show=False):
 return solve(a,[t-a,t,t+a,-w+a,-w,-w-a],show)+2/cos((30-a/2)*D)
def check(a):
 x,y=cont(a*D);t=y/D-a
 f=lambda r:triples(a,*r)
 for z in [[t,t],[t-1,t+1],[t-2,t+2],[t-3,t-3],[t+2,t+2]]:
  m=minimize(f,z,method='Nelder-Mead',tol=1e-6,bounds=[(t-3,t+3)]*2)
  print(a,round(t,3),np.round(m.x,6),round(m.fun,10))
  if z==[t,t]:triples(a,*m.x,True)
if __name__=='__main__':
 for a in [8.05,8,7.9,7.5,7,6.5,6,5.8,5.5,5]:check(a)
