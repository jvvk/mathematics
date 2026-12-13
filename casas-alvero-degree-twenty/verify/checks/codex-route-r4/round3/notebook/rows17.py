from hard import *
from explorelib import labels
from flint import fq_default_ctx,fq_default_poly_ctx
S=[(c,t) for c,t in labels() if t[:2]!=(0,0)]
for line in open('all17.out'):
 if line.startswith('('):
  J=literal_eval(line);idx=Js.index(J);continue
 if idx not in (2,10):continue
 bits=line.split()[0];I=[8+i for i,b in enumerate(bits) if b=='1']
 U=[k for k in I if k not in J];W=[k for k in range(8,17) if k not in I]
 E=Epoly(17,I,U)
 r=min(I);n=17-r
 if r>=10:continue
 V=[t for c,t in S if all(t[k-8]==c for k in J)]
 print(idx,bits,U,W,flush=True)
 def H(z):
  a=C(20,8)//17;b=C(20,9)//17
  return 1-z**9 if r==8 else b*z-12*a-(b-12*a)*z**9
 F=fq_default_ctx(17,1,'a');P=fq_default_poly_ctx(F)
 from math import lcm
 fac=H(P.gen()).factor()[1];d=lcm(*(g.degree() for g,e in fac))
 F=fq_default_ctx(17,d,'a');P=fq_default_poly_ctx(F)
 R=[F.zero(),F.one()]+[a for a,e in H(P.gen()).roots() if a!=1]
 print('field',d,len(R));assert len(R)==10
 def rec(Y,sign):
  if not any(all(a!=0 or t[i-8]==0 for i,a in Y.items()) and all(a!=b or t[i-8]==t[j-8] for i,a in Y.items() for j,b in Y.items()) and all(a!=b or t[i-8]==t[j-8] for i,a in sign.items() for j,b in sign.items()) for t in V):return
  ren={i:min(j for j,b in Y.items() if a==b) for i,a in Y.items()}
  ren.update({i:min(j for j,b in sign.items() if a==b) for i,a in sign.items()})
  A=collect(E,ren,[i for i,a in Y.items() if a==0])
  A={m:c%17 for m,c in A.items() if c%17}
  def wt(m):return sum(n if i in U else 2 for i in m)
  d=min(map(wt,A),default=99)
  if d>=2*n or d>=n:print('upper',d,{k:str(a)[:15] for k,a in Y.items()},sign,flush=True);return
  B={m:c for m,c in A.items() if wt(m)==d}
  new=sorted({k for m in B for k in m if k not in Y})
  def ev(Z):return sum(c*prod(Z[i] for i in m) for m,c in B.items())
  if not new:
   if ev(Y)==0:print('higher',d,Y,sign,flush=True)
   return
  opts=[R]*len(new)
  if not any(a!=0 for a in Y.values()):opts[0]=R[:2]
  for vec in product(*opts):
   Z={**Y,**dict(zip(new,vec))}
   if ev(Z)==0:rec(Z,sign)
 for signs in product([1,-1],repeat=len(U)-1):
  rec({8:F.one()} if r==9 else {},dict(zip(U,(1,)+signs)))
