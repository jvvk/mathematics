from probe import *
import cmath as cm
def u(t):return cm.exp(1j*t)
def part(a,t):
 b=pi/2-a/2
 q=tan((b-t-a)/2)
 return u(t-a/2)/cos(a/2),u(b)*(1-1j*q)
def path(a,t,w):
 J,T=part(a,t)
 K,U=part(a,w)
 Q=T+U.conjugate()
 return abs(J-Q)+abs(T-J)+abs(U-K)+abs(K-Q.conjugate())
def opt(a):
 from scipy.optimize import minimize_scalar
 t=minimize_scalar(lambda t:path(a,t,t),bounds=(.44,.6),method='bounded',options={'xatol':1e-12}).x
 J,T=part(a,t)
 x=cm.phase(J-2*T.real)-pi/2;y=cm.phase(T-J)-pi/2
 return t,x,y,path(a,t,t)
if __name__=='__main__':
 for aa in [8.1,8.05,8.03,8.02,8.01,8,7.9,7.5,7,6.5,6,5.5]:
  a=aa*D;t,x,y,f=opt(a)
  J,T=part(a,t)
  def fixed(t):
   J,T=part(a,t)
   return (J.conjugate()*1j*u(x)).real+2*T.real*sin(x)+abs(T-J)
  h=.0001
  print(aa,round(f,11), *[round(w/D,5) for w in (t,x,y,y-x-2*a,t-a-x,t+a-y,acos(1/(2*T.real))-t+2*a)], 'fixed',round((fixed(t+h)+fixed(t-h)-2*fixed(t))/h**2,5),'asym',round((path(a,t+h,t-h)-f)/h**2,5))
