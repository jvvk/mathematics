from model import *
from scipy.optimize import brentq
def arc(a,r,verbose=False):
 b=pi/2-a/2
 X=.5/cos(r)
 q=(X-cos(b))/sin(b)
 t=b-2*atan(q)-a
 T=u(b)*(1-1j*q)
 e=brentq(lambda e:2*X*cos(r+a-e)-2*cos(e)+1,0,a)
 d=brentq(lambda d:dot(T,u(t+d))-2*cos(d)+1,0,a)
 x=r+a-e;y=t+d
 f=y-x+2*(sin(e)-e+sin(d)-d)+X*(2*sin(x)-sin(y))+T.imag*cos(y)
 if verbose:return r,t,x,y,t-r-a-e-d
 return 2*f
if __name__=='__main__':
 for A in [5.1,5,4.9,4.85,4.84,4.83,4.8,4.7,4.6,4.5,4.4,4.3,4.2,4.1,4,3.9,3.8,3.7,3.6,3.5,3]:
  a=A*D
  def calc(f):return minimize_scalar(lambda r:f(a,r),bounds=(14*D,21*D),method='bounded',options={'xatol':1e-14})
  m=calc(arc)
  print(A,*(round(z/D,5) for z in arc(a,m.x,True)),*(round(1e6*(m.fun-calc(lambda a,r:poly(a,r,n)).fun),4) for n in [2,3]))
