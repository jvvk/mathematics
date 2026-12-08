from check import *

def run(n):
 world=list(invs(n));marks=0;transitions=0
 for y in world:
  for p,q in enumerate(y):
   if p>q:continue
   covers={tau(y,i,p) for i in range(p) if ilen(tau(y,i,p))==ilen(y)+1}
   assert covers=={tau(y,i,p) for i in active(y,p)}
   support={k for v in covers for k,(a,b) in enumerate(zip(ranks(v),ranks(y))) if a!=b}
   assert support==H(y,p)|H(y,q)
   for i in range(p):
    g=tau(y,i,p)
    if g!=y:assert g[q]<p and all(g[t]==y[t] for t in range(q+1,n))
   marks+=1
  if not rothe(y):continue
  z=y;y,p,q=eta(z);m=mute(z);R=add(pm(y),pm(z),-1)
  assert {i for i,j in pivots(pm(z),q,p)}==set(active(y,q))
  assert {(i,j) for i in range(n) for j in range(n) if R[i][j] and (i,j) in m}=={(p,q),(q,p)}
  m0=m-{(p,q),(q,p)}
  assert all((r,s) in m0 for i,j in m0 for r in range(i+1) for s in range(j+1))
  transitions+=1
 print(f'LEMMAS N={n}: marked_orbits={marks}, transitions={transitions}, free-rise/support/pivot/T-local/M0 failures=0',flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):run(n)
