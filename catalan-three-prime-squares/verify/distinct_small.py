from math import isqrt
M=3000
ps=[p for p in range(5,isqrt(3*M*M)+1) if all(p%d for d in range(2,isqrt(p)+1))]
sq={p*p:p for p in ps}
def triples(m):
 for i,p in enumerate(ps):
  if p>=m: break
  b=3*m*m-p*p
  for j in range(i,len(ps)):
   q=ps[j]
   if 2*q*q>b: break
   r=sq.get(b-q*q)
   if r: yield (p,q,r)
for n in (100,300,1000,M):
 ms=[m for m in range(7,n+1,2) if m%5]
 ts={m:list(triples(m)) for m in ms}
 if n==100:
  for m,t in ts.items(): print(m,len(t),t[:3])
 misses=[m for m,t in ts.items() if not any(p<q<r for p,q,r in t)]
 print(n,len(ms),'no nondiagonal',[m for m,t in ts.items() if not t],'distinct misses',[m for m,t in ts.items() if not any(p<q<r for p,q,r in t)])
 print('distinct triples',sum(p<q<r for t in ts.values() for p,q,r in t),'two equal',sum(p==q or q==r for t in ts.values() for p,q,r in t))
assert misses==[7,19,51], misses
print('OK: up to',M,'only 7, 19, 51 lack three distinct primes')
