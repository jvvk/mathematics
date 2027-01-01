import numpy as np
from poly import *
from scipy.optimize import minimize
from round2.experiments.extra import fixed
def mix(a,t,w,show=False):
 J,T=part(a,t)
 K,U=part(a,w)
 Q=T+U.conjugate()
 x=cm.phase(J-Q)-pi/2;y=cm.phase(T-J)-pi/2
 W=Q.conjugate()
 z=w-a
 def eq(e):
  return (W.conjugate()*u(z-e)).real+1-2*cos(e)
 e=brentq(eq,-.09,.16)
 d=brentq(lambda d:(U.conjugate()*u(w+d)).real+1-2*cos(d),0,a)
 x2=z-e
 if show:return np.array([x,x2,y-x-2*a,a-d-e])/D
 return abs(J-Q)+abs(J-T)+a-d-e+2*(sin(e)+sin(d))+(U.conjugate()*1j*u(w+d)-W.conjugate()*1j*u(x2)).real
if __name__=='__main__':
 for aa in [8.03,8.028,8.027,8.026,8.025,8.024,8.023]:
  a=aa*D;t,x,y,f=opt(a)
  v,d,w,e,h,F=fixed(aa)
  m=minimize(lambda p:mix(a,*p),[t,v*D],tol=1e-12)
  print(aa,round((f-F)*1e9,4),round((m.fun-F)*1e9,4),m.x/D,mix(a,*m.x,True))
