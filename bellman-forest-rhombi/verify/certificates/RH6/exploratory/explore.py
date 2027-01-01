import numpy as np
from math import *
from scipy.optimize import minimize, minimize_scalar
D=pi/180

def data(a,r):
 b=pi/2-a/2
 X=.5/cos(r); q=(X-cos(b))/sin(b)
 t=b-2*atan(q)-a
 return t,X,sin(b)-q*cos(b)
def excess(u,v,g):
 return 2*(np.sin(u)-u+np.sin(v)-v)+np.where(g<=u+v,u-np.sin(u)+v-np.sin(v)+np.tan(g/2)*(np.cos(u)+np.cos(v))-g,0.)
def mass(a,r,g,d):
 t,X,Y=data(a,r)
 x=r+d[0];y=t+d[-1]
 return 2*X*sin(x)+Y*cos(y)-X*sin(y)+y-x+excess(a-d[:-1],d[1:],g).sum()
def top(a,r,g):
 n=len(g)+1
 def fun(h,detail=False):
  d=a*h
  t,X,Y=data(a,r)
  x=r+d[0];y=t+d[-1]
  u=a-d[:-1];v=d[1:]
  mask=g<=u+v
  du=np.where(mask,np.cos(u)-1-np.tan(g/2)*np.sin(u),2*(np.cos(u)-1))
  dv=np.where(mask,np.cos(v)-1-np.tan(g/2)*np.sin(v),2*(np.cos(v)-1))
  grad=np.r_[2*X*cos(x)-1,dv]-np.r_[du,X*cos(y)+Y*sin(y)-1]
  if detail:return grad
  return -mass(a,r,g,d)/a**3,-grad/a**2
 opt=minimize(fun,np.r_[.1,np.full(n-2,.5),.9],method='L-BFGS-B',jac=True,bounds=[(0,1)]*n,options={'ftol':1e-15,'gtol':1e-12})
 return -opt.fun*a**3,opt.x
def solve(A,n,init=None):
 a=A*D
 rmax=minimize_scalar(lambda r:abs(data(a,r)[0]-r-2*(n-1)*a),bounds=(0,25*D),method='bounded',options={'xatol':1e-14}).x
 def fun(h,detail=False):
  r=h[0]*D; t=data(a,r)[0]
  g=a*(1+h[1:]/h[1:].sum()*max(0,(t-r)/a-2*(n-1)))
  L,d=top(a,r,g)
  if detail:return L*2,r/D,g/a,d
  return L/a**3
 start=min((16.6+.31*A),rmax/D)
 if init is None:init=np.ones(n-1)
 opt=minimize(fun,np.r_[start,init],method='SLSQP',bounds=[(min(start,10),rmax/D)]+[(0,3)]*(n-1),constraints=[{'type':'eq','fun':lambda h:h[1:].sum()-1}],options={'ftol':1e-12,'eps':1e-6})
 return fun(opt.x,1)
def trial(A,n):
 trials=[np.ones(n-1)]
 if n>=3:
  trials.extend([np.eye(n-1)[i] for i in {0,1,n-2}])
  trials.append(np.r_[1,np.zeros(n-3),1])
 out=min([solve(A,n,w/w.sum()) for w in trials],key=lambda x:x[0])
 L,r,g,d=out
 print('%6.3f %d %.11f %9.5f'%(A,n,L,r),np.round(g,4),np.round(d,4),np.round(g-1+d[:-1]-d[1:],4),flush=True)
if __name__=='__main__':
 for A in [4.823,4.8,4.79,4.5,4,3.9,3.8,3.7,3.6,3.5,3.3,3.1,3,2.9,2.8,2.7,2.6,2.5,2.4,2.3,2.2,2.1,2,1.9,1.8,1.7,1.6,1.5,1.4,1.3,1.2,1.1,1.0,.8,.6]:
  for n in range(max(2,int(9/A)),max(2,int(9/A))+2):trial(A,n)
