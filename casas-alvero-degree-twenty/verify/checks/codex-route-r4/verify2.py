from ratios17 import *
from p17m7 import Epoly
from math import lcm
def H(z,u):
 return 4*(156*u-78)-15*12*u*z+3*z**2-(4*(156*u-78)-15*12*u+3)*z**10
def orbs(r):
 x=fmpz_mod_poly_ctx(17).gen()
 for g,e in (x*H(x,x) if r==9 else x).factor()[1]:
  K=fq_default_ctx(modulus=g,var='a') if g.degree()>1 else fq_default_ctx(17,1,'a')
  t=K.gen() if g.degree()>1 else K(-int(g[0]))
  def T(z,u):return H(z,u) if r==9 else 1-z**10 if r==7 else 15*z-52+37*z**10
  n=K.degree()*lcm(*(p.degree() for p,k in T(fq_default_poly_ctx(K).gen(),t).factor()[1]))
  F=fq_default_ctx(17,n,'a');P=fq_default_poly_ctx(F);x1=P.gen()
  u=P([int(c) for c in g.coeffs()]).roots()[0][0]
  h=T(x1,u);dbl=[a for a,k in h.roots() if k>1]
  R=[F.zero(),F.one()]+[a for a,k in h.roots() if a!=1]
  assert h.degree()==10 and h(0)!=0 and len(dbl)+len(R)==11 and e==1
  yield F,P,({} if r==7 else {7:F.one()} if r==8 else {7:F.one(),8:u}),R,dbl
def search(I,d,a):
 J=Js[2];r=min(I);U=[k for k in I if k not in J];n=17-r
 E=Epoly(17,I,U)
 def rec(Y):
  ren={k:min(j for j in Y if Y[k]==Y[j]) for k in Y if Y[k] not in dbl}
  if any(Y.get(k,1)==0 for k in [10,16]):return
  A={m:c%17 for m,c in collect(E,ren,[k for k in Y if Y[k]==0]).items() if c%17}
  def wt(m):return sum(n if k in I else 2 for k in m)
  w=min(map(wt,A),default=99)
  B={m:c for m,c in A.items() if wt(m)==w}
  if w>=n:
   if w==n and d and all(m[0] in I for m in B):
    if all(sum(c*sg[U.index(m[0])] for m,c in B.items())%17 for sg in product([-1,1],repeat=len(U))):return
   assert r==7 and w==10
   print('top',I,d,w,Y,B)
   if I==[7,13,14,15,16]:
    assert Y=={12:0,11:0,9:0,10:1} and d==2 and a==10
    assert B=={(8,8,10,10,10):11,(8,)*5:4,(7,):7}
    assert all((11*z*z+4*z**5)**2*40+7*7*2!=0 for z in R)
   elif I==[7,11,12,14,15,16]:
    assert Y=={13:0,9:0,10:1,8:0} and B=={(12,):5,(7,):12} and d
   else:
    assert I in ([7,10,11,12,14,15,16],[7,8,10,14,16],[7,8,9,10,12,14,16],[7,8,9,10,11,12,14,16])
    assert Y=={j:0 for j in range(7,17) if j not in I}
   return
  new=sorted({k for m in B for k in m if k not in Y})
  for vec in product(R,repeat=len(new)):
   Z={**Y,**dict(zip(new,vec))}
   if r==7 and next((v for v in Z.values() if v!=0),1)!=1:continue
   if sum(c*prod(Z[k] for k in m) for m,c in B.items())!=0:continue
   if new:rec(Z)
   else:
     from lift2 import lift
     lift(F,P,I,Y,dbl)
 for F,P,Y,R,dbl in orbs(r):rec(Y)
def run():
 import all2,ex2
 T=list(table(Js[2]))
 assert len(T)==34 and [t for t in T if min(t[0])>=10]==[([12,13,14,16],6,13)]
 for I,d,a in T:
  if min(I)<12:
   assert a
   search(I,d,a)
 ex2.test2()
 all2.run()
if __name__=='__main__':run()
