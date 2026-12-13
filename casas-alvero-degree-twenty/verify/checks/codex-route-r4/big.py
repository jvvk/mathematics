from probe import *
from flint import *
from p17m7 import Epoly
def large(F,u,v,T,js):
 P=fq_default_poly_ctx(F);x=P.gen()
 fac=T.factor()[1]
 assert all(e==1 for f,e in fac)
 g,= [f for f,e in fac if f.degree()==2]
 h,= [f for f,e in fac if f.degree()>2]
 assert h.degree()%2
 roots=[P.zero()]+[P([-f[0]]) for f,e in fac if f.degree()==1]
 a=x
 for i in range(h.degree()):
  roots.append(a)
  a=a.pow_mod(19**F.degree(),h)
 assert len(roots)==11 and all(a!=b for a,b in combinations(roots,2))
 assert all(T.compose(a)%h==0 for a in roots[1:])
 # Separate the two roots of g as m +/- sqrt(D).
 m=-g[1]/2; D=m*m-g[0]
 R=[(a,P.zero()) for a in roots]+[(P([m]),P([k])) for k in [1,-1]]
 for J in js:
  E=Epoly(19,J,[])
  def rec(Y):
   ren={i:min(j for j in Y if Y[j]==a) for i,a in Y.items()}
   A={t:c%19 for t,c in collect(E,ren,[i for i,a in Y.items() if not a]).items() if c%19}
   d=min(map(len,A));assert d<9
   B={t:c for t,c in A.items() if len(t)==d}
   new=sorted({k for t in B for k in t if k not in Y})
   def terms(t,c,Z):
    a,b=P([c]),P.zero()
    for k in t:
     r,s=R[Z[k]]
     a,b=a*r+D*b*s,a*s+b*r
    return a,b
   opts=[[terms(t,c,{**Y,**dict(zip(new,l))}) for l in product(range(13),repeat=len(new))] for t,c in B.items()]
   for l,parts in zip(product(range(13),repeat=len(new)),zip(*opts)):
    if sum(a for a,b in parts)%h==0 and sum(b for a,b in parts)%h==0:
     assert new,(J,Y)
     rec({**Y,**dict(zip(new,l))})
  rec({7:roots.index(P.one()),8:roots.index(P([u])),9:roots.index(P([v]))})
 print('large',F.degree(),'passed')
if __name__=='__main__':
 from notebook.f7pairs import pairs,H
 for F,u,v,e in pairs():
  if F.degree() in (84,43):
   large(F,u,v,H(fq_default_poly_ctx(F).gen(),u,v),[J for J in Js if min(J)==10])
