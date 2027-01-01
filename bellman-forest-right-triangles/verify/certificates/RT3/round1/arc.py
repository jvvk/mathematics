"""Floating optimization only. A result outside the angle and contact conditions need not escape."""
from math import *
import numpy as np
from scipy.optimize import minimize
def params(t,a,b):
 k=tan(radians(t));r=1/k;R=r+k
 z=(cos(b)+k*sin(b)-1)/(R*cos(b))
 X=1-r*z
 y=(k*X+z-tan(a/2))/R
 m=atan2(z,X-2*y)
 A=((k*X+z-sin(b))/cos(b))
 L=2*(A+b-a+tan(a/2))/R+hypot(z,X-2*y)
 q=(sin(a)+sin(m))/R
 P=cos(b)-(2*(sin(b)-sin(a))+(k-r)*(cos(a)-cos(b)))/R
 p=P-q
 return L,A/R,degrees(m),p,q,P+2*(b-a)/R,r*cos(a)-2*sin(b)-sin(m),X,y,z
def solve(t):
 res=minimize(lambda ab:params(t,*ab)[0],[.27,.35],bounds=[(.05,radians(t))]*2,constraints=[dict(type='ineq',fun=lambda x:x[1]-x[0])],method='SLSQP',tol=1e-14)
 a,b=res.x
 return [degrees(a),degrees(b),*params(t,a,b)]
if __name__=='__main__':
 for t in [29,30,30.1,31,32,33,34,35,36,37,38,38.13,39]:
    print(t,np.round(solve(t),6))
def dual(t,a,b,p,q,N=100):
 k=tan(radians(t));r=1/k;R=r+k
 plus=[];minus=[]
 for u,x,y in [(0,p,q)]+[(u,(b-a)/N/R,(b-a)/N/R) for u in np.linspace(a,b,N+1)[:-1]+(b-a)/N/2]:
    rot=np.exp(-1j*u)
    plus.extend([(1+1j*r)*rot.conjugate()*x,(1-1j*k)*rot.conjugate()*y])
    minus.extend([(1+1j*k)*rot*x,(1-1j*r)*rot*y])
    if u:
        plus.append(-1j*R*x*rot.conjugate())
        minus.append(1j*R*y*rot)
 plus.append(-1j*R*q)
 minus.append(-1j*R*(p-q))
 def test(arr):
    arr=sorted(arr,key=lambda v:-np.angle(v))
    angles=np.round(90-np.angle(arr,deg=True),4)
    s=np.cumsum([0]+arr)
    for j in [len(arr)-1,len(arr)]:
        norms=abs(s[:,None]-s[None,:])
        if j<len(arr):
            m=norms[:j+1,:j+1];i,l=sorted(np.unravel_index(m.argmax(),m.shape))
            print('pre',round(m.max(),6),angles[i],angles[l-1], 'start max bad',max(angles[np.where(np.triu(m)>1.000001)[0]],default=None))
        else:print('suf',round(norms[j,:].max(),6),min(angles[np.where(norms[j,:-1]>1.000001)[0]],default=None))
 test(plus);test(minus)
