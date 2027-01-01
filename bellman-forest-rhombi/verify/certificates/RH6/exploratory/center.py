import numpy as np
from math import *
def data(a,X):
 b=pi/2-a/2;S=sin(b);C=cos(b)
 q=(np.array(X)-C)/S
 D=complex(sum(X),C*(q[1]-q[0]))
 r=acos(1/abs(D));beta=np.angle(D);y=b-2*np.arctan(q)
 L=y-r+np.array([-beta,beta])
 return 2*(tan(r)-r)+(q+y).sum(),L,tan(r),q
def curv(a,X):
 h=1e-5
 print(a,X)
 for v in [np.array([1,1]),np.array([1,-1])]:
  f0,L0,s0,q0=data(a,X)
  f1,L1,s1,q1=data(a,X+h*v)
  f2,L2,s2,q2=data(a,X-h*v)
  dL=(L1-L2)/(2*h)
  c=(f1+f2-2*f0)/(2*h*h)
  print(dL,c,(s1-s2)/(2*h),'effective',c/dL[0]**2)
if __name__=='__main__':
 for a in [.0001,.03,.06,.085]:
  for x in [.515,.525,.537]:curv(a,[x,x])
