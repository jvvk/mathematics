from lift7 import *
from p17m7 import Epoly
from flint import *
from math import lcm
from flint import *
from math import lcm
def h(z,u,v):
 b9=-11*v;b8=-12*b9*u-66*u**2;b7=-13*b8-78*b9-286
 return 14*b7-b8*z+5*b9*z*z+15*z**3
def H(z,u,v):return h(z,u,v)-h(1,u,v)*z**12
A=fmpz_mod_poly_ctx(19);x=A.gen()
def pairs():
 a=-H(x,x,0);b=H(x,x,1)+a
 assert a.gcd(b)==x-1
 b9=-11*a;b8=-12*b9*x-66*x*x*b;b7=-13*b8-78*b9-286*b
 pol=(14*b7*b**3-b8*a*b**2+5*b9*a*a*b+15*a**3*b)*b**9-(14*b7-b8+5*b9+15*b)*a**12
 for label,f in [('u0',x*H(x,0,x)),('u1',x*H(x,1,x)),('v0',a),('other',pol)]:
  for g,e in f.factor()[1]:
   if label=='other' and (b%g==0 or a%g==0 or g==x):continue
   if label=='v0' and (g==x or g==x-1):continue
   assert f!=0
   d=g.degree()
   F=fq_default_ctx(modulus=g,var='t') if d>1 else fq_default_ctx(19,1,'t')
   t=F.gen() if d>1 else F(-int(g[0]))
   def ev(p):return F([int(c) for c in (p%g).coeffs()])
   u,v=(F.zero(),t) if label=='u0' else (F.one(),t) if label=='u1' else (t,F.zero()) if label=='v0' else (t,ev(a)/ev(b))
   assert u*H(u,u,v)==0 and v*H(v,u,v)==0
   yield F,u,v,e

def branches(js):
 h,e=scaled(19,10,8,7)
 assert singular(h+gb(e+['a']))=='0'
 for j in (7,8):
  h,e=scaled(19,9,j,7)
  assert singular(h+gb(e+['a','D']))=='0'
 for F,u,v,e in pairs():
  P=fq_default_poly_ctx(F)
  T=H(P.gen(),u,v)
  assert T(0)!=0 and T.degree()==12
  n=F.degree()*lcm(*(p.degree() for p,k in T.factor()[1]))
  if n>200:
   from big import large
   large(F,u,v,T,js)
   print('big',F.degree(),n,[(p.degree(),k) for p,k in T.factor()[1]])
   continue
  K=fq_default_ctx(19,n,'a');P=fq_default_poly_ctx(K)
  t=P([int(c) for c in F.modulus().coeffs()]).roots()[0][0]
  def ev(a):return sum(int(c)*t**i for i,c in enumerate(a.to_list()))
  u,v=ev(u),ev(v)
  T=H(P.gen(),u,v)
  yield P,T,{7:K.one(),8:u,9:v}
def search(P,T,Y,J,V):
 F=P.base_field()

 E=Epoly(19,J,[])
 R=[a for a,b in T.roots()]; double=[a for a,b in T.roots() if b>1]
 assert len(R)+len(double)==12
 R+=[F.zero()]
 def rec(Y):
  links={k:min(j for j,a in Y.items() if a==b) for k,b in Y.items() if b not in double}
  zeros=[k for k,a in Y.items() if a==0]
  if not any(all(t[k-7]==0 for k in zeros) and all(t[k-7]==t[v-7] for k,v in links.items()) for t in V):return
  A={m:c%19 for m,c in collect(E,links,zeros).items() if c%19}
  assert A
  d=min(map(len,A));assert d<9
  B={m:c for m,c in A.items() if len(m)==d}
  new=sorted({k for m in B for k in m if k not in Y})
  for vals in product(R,repeat=len(new)):
   Z={**Y,**dict(zip(new,vals))}
   if sum(c*prod(Z[k] for k in m) for m,c in B.items())!=0:continue
   if new:rec(Z)
   else:
    assert d<7
    print('lift',J,d,F.degree())
    lift(P,J,Z,d,R,double,V,E)
 rec(Y)
def middle7(js,S):
 js=[J for J in js if min(J)==10]
 assert len(js)==8
 vs={J:[t for c,t in S if any(t[:3]) and all(t[k-7]==c for k in J)] for J in js}
 for P,T,Y in branches(js):
  for J in js:search(P,T,Y,J,vs[J])
 return js
