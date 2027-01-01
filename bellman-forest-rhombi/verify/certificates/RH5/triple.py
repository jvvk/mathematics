from many import *
import model as o
def setup(A):
 global a,b,r,h,t,K,x,y,f
 a=A*D;b=pi/2-a/2
 m=minimize(lambda x:chain(a,x[0],3,x[1:]),[17.7*D,0.],tol=1e-12)
 f=m.fun/2
 r=m.x[0]
 T=lambda t:u(b)*(1-1j*tan((b-t-a)/2))
 J=lambda r,t:u((r+a+t)/2)/cos((t-r-a)/2)
 t=b-2*atan((.5/cos(r)-cos(b))/sin(b))-a
 h=(r+t)/2+m.x[1]
 x=cmath.phase(J(r,h)-2*T(t).real)-pi/2
 y=cmath.phase(J(h,t)-J(r,h))-pi/2
 s=(cos(h-y)-cos(h-x))/(1+cos(h-r-a))/tan(r)
 K=o.K=(-1j*u(x)-s*u(r)).conjugate()
 o.r,o.t,o.fixed=r,t,lambda r,t:f
 print('setup',A,r/D,h/D,t/D,s/D,K)
def fun(d,ex=False):
 p,w,q=np.array([r,h,t])+np.array(d)*a
 v=[p,p+a,w,w+a,q,q+a,b]
 if ex:
  if d[0]<.35:v.append(p+2*a)
  if d[2]>-.35:v.append(q-a)
 return opt(sorted(v))
if __name__=='__main__':
 from itertools import product
 for A in [3.55,3.5,3.4,3.3,3.2]:
  setup(A)
  for ex in [False,True]:
   z=sorted((round(float(fun(d,ex)),3),d) for d in product([-.5,-.25,0,.25,.5],repeat=3))
   print(ex,z[:3])
