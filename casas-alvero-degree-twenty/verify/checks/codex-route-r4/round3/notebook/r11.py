from low11 import *
from explorelib import labels,expansion
from math import lcm
S=[(c,t) for c,t in labels() if t[:2]!=(0,0)]
def test(Y,V):
 return any(all(a!=0 or a in double or t[i-8]==0 for i,a in Y.items()) and all(a!=b or a in double or t[i-8]==t[j-8] for i,a in Y.items() for j,b in Y.items()) for t in V)
def recurse(Y):
 if not test(Y,V):return
 ren={i:min(j for j,b in Y.items() if a==b) if a not in double else i for i,a in Y.items()}
 A=Counter()
 for m,c in D.items():
  if any(Y.get(i,1)==0 and 0 not in double for i in m):continue
  A[tuple(sorted(ren.get(i,i) for i in m))]+=c
 A={m:c%19 for m,c in A.items() if c%19}
 if not A:print('zero',Y);return
 d=min(map(len,A)); assert d<8
 B={m:c for m,c in A.items() if len(m)==d}
 I=sorted({i for m in B for i in m if i not in Y})
 def ev(Y):return sum(c*prod(Y[i] for i in m) for m,c in B.items())
 if not I:
  if ev(Y)==0:print('higher',idx,d,{i:str(v)[:40] for i,v in Y.items()})
  return
 for t in product(R,repeat=len(I)):
  Z={**Y,**dict(zip(I,t))}
  if ev(Z)==0:recurse(Z)
for K,u,v,w,e in pairs():
 P=fq_default_poly_ctx(K);z=P.gen();T=H(z,u,v,w)
 d=K.degree();n=d*lcm(*(g.degree() for g,k in T.factor()[1]))
 print('orbit',d,n,flush=True)
 if n>150:continue
 F=fq_default_ctx(19,n,'a');P=fq_default_poly_ctx(F)
 t=P([int(c) for c in K.modulus().coeffs()]).roots()[0][0]
 def ev(a):return sum(int(c)*t**i for i,c in enumerate(a.to_list()))
 u,v,w=map(ev,[u,v,w])
 T=H(P.gen(),u,v,w)
 R=[a for a,b in T.roots()];double=[a for a,b in T.roots() if b>1]
 assert len(R)+len(double)==11
 if 0 not in R:R.append(F.zero())
 for idx in [3,4,9,10]:
  J=Js[idx];D=expansion(J)
  V=[t for c,t in S if all(t[i-8]==c for i in J)]
  recurse({8:w,9:u,10:v})
