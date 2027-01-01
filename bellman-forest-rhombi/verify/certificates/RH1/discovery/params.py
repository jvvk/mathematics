from math import *
from scipy.optimize import brentq
def data(n):
 h=radians(n)/2
 b=pi/2-h;p=b-2*h
 C=cos(b);S=sin(b)
 def f(x):
  d=max(0,p-x)
  a=b-acos(2*sin(x)*S)
  return 2*(C+S*tan((b-a)/2))*cos(x)-(2*cos(d)-1)
 x=brentq(f,0,pi/6) if f(pi/6)<0 else pi/6
 d=max(0,p-x);y=x+2*d
 a=b-acos(2*sin(x)*S)
 return [degrees(x),degrees(y),degrees(a),degrees(p),2*(a-y+2*sin(d)+cos(a)/S),(2*cos(d)-1)/cos(x)*cos(h)]
for n in range(30,47):print(n,*[round(z,7) for z in data(n)])
