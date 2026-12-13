from low11 import *
from explorelib import expansion
for K,u,v,w,e in pairs():
 if K.degree()!=107:continue
 P=fq_default_poly_ctx(K);z=P.gen();T=H(z,u,v,w)
 g=next(g for g,k in T.factor()[1] if g.degree()==8)
 R=[P.zero(),P.one(),P([u]),P([v])]
 a=z
 for _ in range(8):
  R.append(a)
  a=a.pow_mod(19**107,g)
 print('roots',len(R),a==z)
 assert all(H(x,P([u]),P([v]))%g==0 for x in R[1:])
 for i in [3,4,9,10]:
  D=expansion(Js[i])
  Y={8:P.one(),9:P([u]),10:P([v])}
  for d in [1,2,3]:
   Q={m:c%19 for m,c in D.items() if c%19 and len(m)==d}
   B=sorted({k for m in Q for k in m if k not in Y})
   hits=[]
   for t in product(R,repeat=len(B)):
    Z={**Y,**dict(zip(B,t))}
    if sum(c*prod(Z[k] for k in m) for m,c in Q.items())%g==0:hits.append(t)
   print(i,d,B,len(hits),[tuple(R.index(a) for a in v) for v in hits][:15])
   if len(hits)!=1:break
   Y.update(zip(B,hits[0]))
