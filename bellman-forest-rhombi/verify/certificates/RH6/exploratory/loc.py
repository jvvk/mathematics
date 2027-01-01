from math import *
import numpy as np
from scipy.optimize import linprog, minimize_scalar
def locate(A):
 a=A*pi/180;b=pi/2-a/2;S=sin(b);C=cos(b)
 def val(r):
  q=(.5/cos(r)-C)/S
  return 2*(tan(r)-r+b+q-2*atan(q))
 o=minimize_scalar(val,bounds=(.25,.4),method='bounded')
 U=o.fun
 if A>=4:U-=.35*a**3*2
 print(A,U,o.x,b-2*atan((.5/cos(o.x)-C)/S))
 rows=[];rhs=[]
 for x in np.arange(.18,.48,.01):
  def cost(y):
   h=y-x;k=int(h/(2*a)+.0000001)-1
   return (k*(a**3/3)+(h/2-k*a)**3/3)
  ys=np.unique(np.r_[np.arange(x+2*a,.9,.03),np.arange(x+2*a,.9,2*a)])
  def co(y):
   return y-x+cos(y)/S-cost(y),2*sin(x)-sin(y)-C*cos(y)/S
  for y in ys:
   k,w=co(y)
   for z in ys:
    j,v=co(z)
    rows.append([w,v,S-2*sin(x)]);rhs.append(U-k-j)
 for c in [[1,1,-1],[-1,-1,1],[1,0,0],[-1,0,0],[0,0,-1],[-1,1,0]]:
  r=linprog(c,rows,rhs)
  if r.success:
   l,t,h=r.x;X=l+t-h
   print('%.6f %.6f %.6f r=%.5f y1=%.5f y2=%.5f L/a %.4f'%(l,t,h,acos(1/X) if X>1 else 0,b-2*atan((l-C)/S),b-2*atan((t-C)/S),(b-2*atan((l-C)/S)-(acos(1/X) if X>1 else 0))/a))
if __name__=='__main__':
 for A in [4.823,4.5,4,3,2,1]:locate(A)
