exec(open('discover.py').read().split('for A in')[0])
import numpy as np
def parameters(A):
 global a,b,r,t,T,J,x,y,s,K,m
 a=A*D;b=pi/2-a/2
 T=lambda t:u(b)*(1-1j*tan((b-t-a)/2))
 J=lambda r,t:u((r+a+t)/2)/cos((t-r-a)/2)
 r=minimize_scalar(lambda r:poly(a,r,2),bounds=(14*D,21*D),method='bounded',options={'xatol':1e-14}).x
 t=b-2*atan((.5/cos(r)-cos(b))/sin(b))-a
 x=cmath.phase(J(r,t)-2*T(t).real)-pi/2
 y=cmath.phase(T(t)-J(r,t))-pi/2
 s=(cos(t-y)-cos(t-x))/(1+cos(t-r-a))/tan(r)
 K=(-1j*u(x)-s*u(r)).conjugate()
 m=(2*K.real+1j*u(y))
 m=(m.conjugate()*u(b)).imag/sin(b-t-a)
 print(A,'x y r t s m',*(round(z/D,5) for z in (x,y,r,t,s,m)))
def dot(x,y):return (x.conjugate()*y).real
def fixed(r,t):
 L=K.conjugate()
 s=-dot(L,u(r))+sqrt(1-abs(K)**2+dot(L,u(r))**2)
 x=cmath.phase(L+s*u(r))+pi/2
 y=cmath.phase(T(t)-J(r,t))-pi/2
 return s+dot(J(r,t),1j*(u(x)-u(y)))+dot(T(t),2*K.real+1j*u(y))
for A in [5.9,5.5,5,4.85]:
 parameters(A)
 h=.00001
 print('grad',[(fixed(r+h*i,t+h*j)-fixed(r-h*i,t-h*j))/(2*h) for i,j in [(1,0),(0,1)]])
 print('hess',[(fixed(r+h*i,t+h*j)+fixed(r-h*i,t-h*j)-2*fixed(r,t))/h**2 for i,j in [(1,0),(0,1),(1,1)]])
from scipy.optimize import minimize
def opt(d,verbose=False):
 z=np.exp(1j*np.array(d))
 W=np.tri(len(z))*z
 L=K.conjugate()
 B=np.array([z.real,z.imag])
 trial=np.full(len(z),.3/(len(z)-1));trial[-1]=.8
 res=minimize(lambda m:-m.sum(),trial,jac=lambda m:-np.ones(len(z)),bounds=[(0,None)]*len(z),constraints=[dict(type='eq',fun=lambda m:B@m-[K.real,K.imag],jac=lambda m:B),dict(type='ineq',fun=lambda m:1-abs(L+W@m)**2,jac=lambda m:-2*((L+W@m).conjugate()[:,None]*W).real)],method='SLSQP',tol=1e-12)
 if verbose:print(np.round(res.x/D,4),res.success)
 return (-res.fun-fixed(r,t))*1e6
if __name__=='__main__':
 for A in [5.9,5.6,5.3,5,4.9,4.8]:
  parameters(A)
  for off in [-2,-1,0,1,2]:
   v=t+D*off
   print(off,*[round(opt([v-2*a-h*D,v-a-h*D,v,v+a,b]),2) for h in [0,.5,1,1.5,2,2.5,3,4]])
