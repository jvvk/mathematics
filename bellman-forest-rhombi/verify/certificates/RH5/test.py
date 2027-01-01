from model import *
import model as o
for A in [5.9,5.5,5.1,5,4.9]:
 parameters(A)
 r,t,a,b=o.r,o.t,o.a,o.b
 for x in np.arange(-3.5,3.51,.5):
  print(x,*[round(opt(sorted([r+D*x,r+D*x+a,t+D*y,t+D*y+a,b]))) for y in np.arange(-3.5,3.51,.5)])
