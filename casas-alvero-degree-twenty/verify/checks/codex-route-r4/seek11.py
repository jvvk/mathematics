from tri import *
from p17m7 import Epoly
from math import lcm
def orb(F,y,T):
 P=fq_default_poly_ctx(F)
 n=F.degree()*lcm(*(g.degree() for g,e in T.factor()[1]))
 if n>200:print('BIG',n);return
 K=fq_default_ctx(19,n,'a');P=fq_default_poly_ctx(K)
 t=P([int(c) for c in F.modulus().coeffs()]).roots()[0][0]
 def ev(a):return sum(int(c)*t**i for i,c in enumerate(a.to_list()))
 return K,{k:ev(a) for k,a in y.items()},P([ev(a) for a in T.coeffs()])
def seek(F,y,T,S):
 for i in (3,4,10):
  J=Js[i];D=Epoly(19,J,[])
  V=S[i]
  R=[a for a,e in T.roots() if a!=0]+[F.zero()]
  assert len(R)-int(T(0)!=0)+sum(e-1 for a,e in T.roots())==T.degree()
  dbl=[a for a,e in T.roots() if e>1 or a==0]
  def rec(Y):
   links={k:min(j for j,a in Y.items() if a==b) for k,b in Y.items() if b not in dbl}
   zeros=[k for k,a in Y.items() if a==0 and a not in dbl]
   if not any(all(t[k-7]==0 for k in zeros) and all(t[k-7]==t[v-7] for k,v in links.items()) for t in V):return
   A={m:c%19 for m,c in collect(D,links,zeros).items() if c%19}
   assert A
   d=min(map(len,A));assert d<8
   B={m:c for m,c in A.items() if len(m)==d}
   new=sorted({k for m in B for k in m if k not in Y})
   for vals in product(R,repeat=len(new)):
    Z={**Y,**dict(zip(new,vals))}
    if sum(c*prod(Z[k] for k in m) for m,c in B.items())!=0:continue
    if new:rec(Z)
    else:print('lift',i,d,F.degree(),Z,dbl)
  rec(y)
def later():
 F=fq_default_ctx(19,1,'a');x=fq_default_poly_ctx(F).gen()
 y={7:F.zero(),8:F.zero(),9:F.one(),10:F(10)}
 h=15*(-100)*x**3+5*x**4
 return F,y,h-h(1)*x**12
def sv():
 S=[(c,t) for c,t in labels(7) if any(t[:3])]
 return {i:[t for c,t in S if all(t[k-7]==c for k in J)] for i,J in enumerate(Js) if i in (3,4,10)}
if __name__=='__main__':
 S=sv()
 seek(*orb(*later()),S)
 for F,y,T,e in data():
  if F.degree() not in (1,2,9,11) or T.degree()!=12:continue
  u=orb(F,y,T)
  if u:seek(*u,S)
