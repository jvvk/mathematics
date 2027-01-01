from math import *
import cmath
from scipy.optimize import minimize_scalar
D=pi/180
u=lambda x:cmath.exp(1j*x)
def poly(a,r,n,info=False):
 b=pi/2-a/2
 X=.5/cos(r)
 q=(X-cos(b))/sin(b)
 y=b-2*atan(q)
 T=u(b)*(1-1j*q)
 g=(y-r-n*a)/(n-1)
 p=[2*X]+[u(r+a+g/2+i*(a+g))/cos(g/2) for i in range(n-1)]+[T]
 ds=[z-w for w,z in zip(p,p[1:])]
 f=2*sum(map(abs,ds))
 if not info:return f
 x,l=[cmath.phase(z)-pi/2 for z in [ds[0],ds[-1]]]
 print('%5.2f %d %.10f'%(a/D,n,f),*(round(j/D,4) for j in (r,y,g,x-r,y-l,l-x-2*g,(a-g/2)-(x-r),(a-g/2)-(y-l))))
for A in [5.9,5.7,5.5,5.3,5.1,5,4.9,4.7,4.5,4.3,4.1,3.9,3.7,3.5,3.3,3,2.9,2.7,2.5,2,1,.5]:
 a=A*D
 for n in range(max(2,round(9/A)),round(9/A)+2):
  m=minimize_scalar(lambda r:poly(a,r,n),bounds=(14*D,21*D),method='bounded',options={'xatol':1e-14})
  poly(a,m.x,n,True)
