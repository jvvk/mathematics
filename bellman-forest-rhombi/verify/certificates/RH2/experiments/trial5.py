from trial import *
for a in [9.1,9.2,9.4,9.6282]:
 f=optarc(a)
 q=35.35
 def side(v,i):
  if i==0:return [19.65,20.45,v,v+a]
  if i==1:return [v-a,v,q,v+a]
  if i==2:return [v,v+a]
  return [v,21.0,q-a,v+a]
 for i,j in [(0,1),(1,1),(1,2),(0,2),(2,2),(0,3),(1,3),(2,3),(3,3)]:
   bounds=[(q-a,19.65+a),(q-a,q),(21.0,q-a),(19.36,21.0)]
   bd=[bounds[i],bounds[j]]
   def fun(z):
    v,w=z
    return (solve(a,side(v,i)+[-s for s in side(w,j)])-min(f,0))*1e6
   g=[np.linspace(*b,6) for b in bd]
   x=min([(v,w) for v in g[0] for w in g[1]],key=fun)
   m=minimize(fun,x,bounds=bd,method='Nelder-Mead',tol=.0005)
   print(q,i,j,round(m.fun,3),np.round(m.x,4),flush=True)
