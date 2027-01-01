import numpy as np
from math import *
def test(a,d=0,e=0):
 h=radians(a/2);b=pi/2-h;l=pi/6-h;p=pi/6+h
 v=-l+radians(e);u=p-radians(d)
 r=sin(b-pi/3)/sin(b-v);j=sin(pi/3-v)/sin(b-v)
 m=(sin(b-pi/3)-r*sin(b+v))/sin(b-u)
 k=(sin(pi/3-u)+r*sin(u+v))/sin(b-u)
 x=np.array([j,r,m,k])*np.exp(1j*np.array([-b,-v,u,b]))
 print(a,d,e,np.round([r,m,k,j,sum(abs(x))-2/cos(l)],6),np.round([abs(x.sum()),abs(sum(x[2:])),abs(sum(x[:3]))],6))
for a in [30,28,25,20,15,10]:
 test(a);test(a,1,1);test(a,a/2,a/2)
