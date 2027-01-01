from trial import *
from extra import fixed
for a in [8.1,8.2,8.3,8.5,8.8,9.1]:
 f=fixed(a)[-1]-2/cos(radians(30-a/2))
 for q in [34.1]:
  def side(v,i):
   if i==0:return [19.5,20.6,v,v+a]
   if i==1:return [v-a,v,q,v+a]
   if i==2:return [v,v+.75,v+a,v+2*a] if v<24 else [v,v+a,v+2*a]
   return [v,v+.8,v+1.6,v+a,v+2*a]
  for i,j in [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(1,3),(2,3),(3,3)]:
   bounds=[(q-a,18.95+a),(q-a,q),(20.5,q-a),(18.95,20.5)]
   bd=[bounds[i],bounds[j]]
   def fun(z):
    v,w=z
    return (solve(a,side(v,i)+[-s for s in side(w,j)])-f)*1e6
   g=[np.linspace(*b,6) for b in bd]
   x=min([(v,w) for v in g[0] for w in g[1]],key=fun)
   m=minimize(fun,x,bounds=bd,method='Nelder-Mead',tol=.0005)
   print(a,q,i,j,round(m.fun,2),np.round(m.x,3),flush=True)
