import sys
sys.path.insert(0,'round1/discovery')
from dual import *
from scipy.optimize import minimize_scalar
def sym(a,v,show=False):
 return solve(a,[-v-a,-v,v,v+a],show)+2/cos(radians(30-a/2))
if __name__=='__main__':
 for a in [9.75,9.7,9.65,9.62,9.5,9,8,7,6,5,4,3,2,1]:
  print(a)
  for v in np.arange(16,40-a,.5):
   f=sym(a,v)
   if f<sym(a,v-.5) and f<sym(a,v+.5):
    res=minimize_scalar(lambda t:sym(a,t),bounds=(v-.5,v+.5),method='bounded')
    print(res.x,res.fun);sym(a,res.x,1)
  print('at extremes',*(sym(a,t) for t in (28-a,28)))
