from triple import *
import triple as o
from itertools import product
def test(d,c=.5):
 a,b,r,h,t=o.a,o.b,o.r,o.h,o.t
 p,w,q=np.array([r,h,t])+np.array(d)*a
 v=[p,p+a,w,w+a,q,q+a,b]
 L=r+c*a
 H=t-c*a
 return min((opt(sorted(v+[i,j])),k) for k,(i,j) in enumerate(product([L+a,p+2*a],[H,q-a])))
for A in [3.55,3.5,3.45,3.4,3.3]:
 setup(A)
 z=sorted((test(d),d) for d in product([-.5,-.25,0,.25,.5],repeat=3))
 print(z[:4])
