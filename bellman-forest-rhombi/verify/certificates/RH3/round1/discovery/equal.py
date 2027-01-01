from math import *
import numpy as np
def eq(a,v,u,w,z,show=False):
 b=radians(90-a/2);l=radians(30-a/2)
 v,u,w,z=np.radians([v,u,w,z])
 A=sin(b-v)+sin(b-u);B=sin(b+w);C=sin(b+v);D=sin(b-w)+sin(b-z)
 r=sin(l)*(D-B)/(A*D-B*C);s=sin(l)*(A-C)/(A*D-B*C)
 k=(sin(pi/3)-r*(sin(v)+sin(u))+s*sin(w))/sin(b)
 j=(sin(pi/3)-s*(sin(w)+sin(z))+r*sin(v))/sin(b)
 h=np.array([j,s,s,r,r,k]);x=h*np.exp(1j*np.array([-b,-z,-w,v,u,b]))
 norm=max(abs(x.cumsum()).max(),abs(x[::-1].cumsum()).max())
 if show:print(a,np.round(h,3),norm,h.sum()-2/cos(l)*norm)
 return h.sum()-2/cos(l)*norm
if __name__=='__main__':
 for a in [30,25,20,18,16,14,12,10]:
  l=30-a/2;p=30+a/2
  eq(a,l,p,l,p,1)
  for r in [1,3,5,7]:
   print(r,round(min(eq(a,l+i,p+i,l+j,p+j) for i in [-r,0,r] for j in [-r,0,r]),6),end=' ')
  print()
