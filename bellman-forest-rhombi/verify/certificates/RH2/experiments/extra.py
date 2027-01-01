from math import *
from scipy.optimize import root as solve_root
def fixed(a):
 a=radians(a);b=pi/2-a/2;S=sin(b);C=cos(b)
 def eq(p,fin=False):
  v,d,x=p;y=v+d
  h=max(v-a-x,0)
  q=tan((b-v-a)/2)
  X=C+S*q;Y=S-C*q
  U=cos(a-d)-q*sin(a-d)
  l=-(1+q*q)/2
  if fin:return 2*(v-d-x+2*sin(d)+X*(2*sin(x)-sin(y))+Y*cos(y)-2*(h-sin(h)))
  return [2*X*cos(x)+1-2*cos(h),2*cos(d)-1-U,1+l*(2*S*sin(x)-cos(b-y))-U-2*(1-cos(h))]
 p=solve_root(eq,list(map(radians,[28,7,19]))).x
 v,d,x=map(degrees,p)
 return v,d,x,v-degrees(a)-x,degrees(a)-d,eq(p,1)
if __name__=='__main__':
 for i in range(91,74,-1):
  print(i/10,*[round(z,10) for z in fixed(i/10)])
