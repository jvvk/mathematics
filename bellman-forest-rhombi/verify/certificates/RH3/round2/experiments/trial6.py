from trial import *
for a in [9.1,9,8.9,8.8,8.7,8.6,8.5]:
 f=optarc(a)
 q=35.35
 t=19.32+(a-9)*.30
 def side(v,i):
  if i==0:return [19.65,20.45,21.2,v,v+a]
  if i==1:return [v-a,v,q,v+a]
  if i==2:return [v,v+a]
  if i==3:return [v,v+a,q]
  return [v,v+.6,v+1.2,v+1.8,v+a,v+2*a]
 for i,j in [(0,1),(0,2),(2,2),(0,3),(1,3),(2,3),(3,3),(0,4),(1,4),(2,4),(3,4),(4,4)]:
   bounds=[(q-a,19.65+a),(q-a,q),(21,q-a),(t,21),(t,21)]
   bd=[bounds[i],bounds[j]]
   def fun(z):
    v,w=z
    return (solve(a,side(v,i)+[-s for s in side(w,j)])-min(f,0))*1e6
   g=[np.linspace(*b,6) for b in bd]
   x=min([(v,w) for v in g[0] for w in g[1]],key=fun)
   m=minimize(fun,x,bounds=bd,method='Nelder-Mead',tol=.0005)
   print(q,i,j,round(m.fun,3),np.round(m.x,4),flush=True)
