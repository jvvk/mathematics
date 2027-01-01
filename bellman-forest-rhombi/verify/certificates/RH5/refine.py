from cases import *
from itertools import product
def step(A):
 parameters(A)
 a,b,r,t=o.a,o.b,o.r,o.t
 for c in [.555,.59,.62,.65]:
  l=r+c*a;h=t-c*a
  def f(d,k):
   p,q=r+a*d[0],t+a*d[1]
   v=[p,p+a,q,q+a,b]
   M=(h+l+a)/2
   choices=[[l,p+2*a],[h+a,q-a],[l+a,h,M],[l+a,h,M-a,M+a]]
   return opt(sorted(v+choices[k]))
  for k in range(4):
   bounds=[(c-1,c),(-c,1-c)]
   res=min([minimize(lambda d:f(d,k),x,method='Nelder-Mead',bounds=bounds,tol=1e-4) for x in [[-.09,.06],[c,0],[0,-c],[c-1,1-c]]],key=lambda v:v.fun)
   print(c,k,round(res.fun,4),np.round(res.x,3))
if __name__=='__main__':step(4.83)
