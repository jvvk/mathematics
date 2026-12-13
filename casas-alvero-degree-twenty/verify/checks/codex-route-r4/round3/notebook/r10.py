from explorelib import *
from base import Js
from flint import fmpz_mod_poly_ctx
A=fmpz_mod_poly_ctx(19);x=A.gen()
def H(z,u):
 return -132*u+66-55*u*z+15*z**2-(3*u+5)*z**11
print((x*H(x,x)).factor())
S=[(c,t) for c,t in labels() if t[:2]!=(0,0)]
def ok(Y,V):
 return any(all(a!=0 or t[i-8]==0 for i,a in Y.items()) and all(a!=b or a in double or t[i-8]==t[j-8] for i,a in Y.items() for j,b in Y.items()) for t in V)
def recurse(Y):
 if not ok(Y,V):return
 ren={i:min(j for j,b in Y.items() if a==b) if a not in double else i for i,a in Y.items()}
 A=Counter()
 for m,c in D.items():
  if any(Y.get(i,1)==0 for i in m):continue
  A[tuple(sorted(ren.get(i,i) for i in m))]+=c
 A={m:c%19 for m,c in A.items() if c%19}
 if not A:print('zero',Y);return
 d=min(map(len,A)); assert d<9
 P={m:c for m,c in A.items() if len(m)==d}
 I=sorted({i for m in P for i in m if i not in Y})
 if not I:
  if evaluate(P,Y)==0:print('higher',idx,d,{i:str(v) for i,v in Y.items()})
  return
 for t in product(R,repeat=len(I)):
  Z={**Y,**dict(zip(I,t))}
  if evaluate(P,Z)==0:recurse(Z)
for g,e in (x*H(x,x)).factor()[1]:
 d=g.degree()
 F=fq_default_ctx(modulus=g,var='a') if d>1 else fq_default_ctx(19,1,'a')
 P=fq_default_poly_ctx(F)
 u=F.gen() if d>1 else F(-int(g[0]))
 T=H(P.gen(),u)
 deg=[(a.degree(),b) for a,b in T.factor()[1]]
 print(g,e,deg)
 from math import lcm
 n=d*lcm(*(a for a,b in deg))
 if n>250:continue
 F=fq_default_ctx(19,n,'a')
 P=fq_default_poly_ctx(F)
 U=P([int(v) for v in g.coeffs()]).roots()[0][0]
 T=H(P.gen(),U)
 R=[F.zero()]+[a for a,b in T.roots()]
 double=[a for a,b in T.roots() if b>1];print("double",double);assert len(R)+len(double)==12 and T(0)!=0
 for idx,J in enumerate(Js):
  if min(J)!=10:continue
  D=expansion(J)
  V=[t for c,t in S if all(t[i-8]==c for i in J)]
  recurse({8:F.one(),9:U})
