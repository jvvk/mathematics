from math import *
from scipy.optimize import minimize
def cap(a,t,x):
 h=radians(a/2);b=pi/2-h;l=pi/6-h;x=radians(x);t=radians(t);q=tan(l-t/2)
 X=cos(b)+sin(b)*q;Y=sin(b)-cos(b)*q
 r=(1-2*X*cos(l+t))/sin(l+t-x)
 return 2*(r+hypot(X-r*sin(x),Y-r*cos(x))),2*X-r*sin(x),2*X
for a in [5,8,9,9.5,9.6,9.65,9.68,9.7,9.75]:
 res=minimize(lambda z:cap(a,*z)[0],[2,20],bounds=[(.00001,6),(10,24)],tol=1.e-12)
 print(a,res.x,cap(a,*res.x),res.fun-2/cos(radians(30-a/2)))
