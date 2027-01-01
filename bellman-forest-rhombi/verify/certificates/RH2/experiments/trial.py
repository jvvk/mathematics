from branch import *
from arc import *
def test(a):
 f=optarc(a)
 for q in [34,35,35.6,36]:
  def side(v,i):
   if i==0:return [19.6,20.1,20.6,v,v+a]
   if i==1:return [v-a,v,q,v+a]
   return [v,v+a]
  for i,j in [(0,1),(1,1),(1,2),(0,2),(2,2)]:
   bounds=[(26.3,20.6+a),(26.3,21.6+a),(19.2,26.3)]
   bd=[bounds[i],bounds[j]]
   if i!=1 and j!=1 and q>34:continue
   if 26.3+a<q:continue
   def fun(z):
    v,w=z
    return (solve(a,side(v,i)+[-s for s in side(w,j)])-min(f,0))*1e6
   g=[np.linspace(*b,7) for b in bd]
   x=min([(v,w) for v in g[0] for w in g[1]],key=fun)
   m=minimize(fun,x,bounds=bd,method='Nelder-Mead',tol=.0001)
   print(q,i,j,round(m.fun,3),np.round(m.x,4),flush=True)
for a in map(float,sys.argv[1:]):test(a)
