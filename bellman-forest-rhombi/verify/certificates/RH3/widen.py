from full import *
from scipy.optimize import minimize_scalar
def calc(a,t,show=False):
 J,T=part(a,t)
 th=acos(.5/T.real)
 h=t-2*a-th
 J=u((t+th+a)/2)/cos((t-th-a)/2)
 x=cm.phase(J-2*T.real)-pi/2
 y=cm.phase(T-J)-pi/2
 f=abs(J-2*T.real)+abs(J-T)
 if show:return [th,h,x,y,y-x-2*a-2*h]
 return f
for j in [6,5.965,5.96,5.95,5.94,5.93,5.92,5.9,5.85,5.8,5.75,5.7]:
 a=j*D;v,x,y,f=fix(a)
 m=minimize_scalar(lambda t:calc(a,t),bounds=(v-.01,v+.01),method='bounded',options={'xatol':1e-14})
 print(j,*[round(z/D,6) for z in (v,m.x,*calc(a,m.x,True))],round((2*m.fun-f)*1e6,5))
