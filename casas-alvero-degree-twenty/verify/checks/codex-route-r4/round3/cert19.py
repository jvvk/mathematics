from arithmetic8 import *
from math import lcm
from series import series
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
A=fmpz_mod_poly_ctx(19);x=A.gen()
def h(z,u,v,w=1):
 b10=-10*v
 b9=-(11*b10*u+55*u*u)
 b8=-(12*b9*w+66*b10*w*w+220*w**3)
 return -b8+5*b9*z+15*b10*z*z+5*z**3
def H(z,u,v,w=1):
 return h(z,u,v,w)-h(1,u,v,w)*z**11
def pairs():
 a=-H(x,x,0);b=a+H(x,x,1)
 assert a.gcd(b)==x-1

 # b^12 H(a/b,u,a/b)
 def val(z,t):
  return h(z,x,0)*b+(h(z,x,1)-h(z,x,0))*a
 b10=-10*a;b9=-11*b10*x-55*x*x*b;b8=-12*b9-66*b10-220*b
 pol=( -b8*b**3+5*b9*a*b**2+15*b10*a**2*b+5*a**3*b)*b**8-val(1,1)*a**11
 for label,f in [('u0',H(x,0,x)*x),('u1',H(x,1,x)*x),('v0',a),('other',pol)]:
  assert f!=0
  for g,e in f.factor()[1]:
   if label=='other' and (b%g==0 or a%g==0 or g==x):continue
   if label=='v0' and (g==x or g==x-1):continue
   d=g.degree()
   F=fq_default_ctx(modulus=g,var='t') if d>1 else fq_default_ctx(19,1,'t')
   t=F.gen() if d>1 else F(-int(g[0]))
   def ev(p):return F([int(c) for c in (p%g).coeffs()])
   u,v=(F.zero(),t) if label=='u0' else (F.one(),t) if label=='u1' else (t,F.zero()) if label=='v0' else (t,ev(a)/ev(b))
   assert u*H(u,u,v)==0 and v*H(v,u,v)==0
   yield F,u,v,F.one(),e
 F=fq_default_ctx(19,1,'t');yield F,F.one(),F(10),F.zero(),1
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
 assert A
 d=min(map(len,A)); assert d<8
 B={m:c for m,c in A.items() if len(m)==d}
 I=sorted({i for m in B for i in m if i not in Y})
 def ev(Y):
  val=sum(c*prod(Y[i] for i in m) for m,c in B.items())
  return val%mod if mod is not None else val
 if not I:
  if ev(Y)==0:lift(Y,d)
  return
 for t in product(R,repeat=len(I)):
  Z={**Y,**dict(zip(I,t))}
  if ev(Z)==0:recurse(Z)

def lift(Y,d):
 assert mod is None
 stats[idx,d]+=1
 new=sorted({i for m,c in D.items() if len(m)<=d+1 and c%19 for i in m if i not in Y})
 for t in product(R,repeat=len(new)):
  Z={**Y,**dict(zip(new,t))}
  if not test(Z,V):continue
  for k in range(8,19):
   if k not in J and k not in Z:
    assert min(j for j in (*J,19) if j>k)-k>d+1
  if any(series(J,Z,P,d,D)):
   assert len(Z)==11-len(J)
   print('extra order',idx,d)
   assert not any(series(J,Z,P,3,D))

def middle(Js,V5,expansion):
 global double,R,mod,P,D,V,idx,J,stats
 stats=Counter()
 done=[i for i,J0 in enumerate(Js) if min(J0) in [10,11] and i!=10]
 for r in [10,11]:
  def orbits():
   if r==11:
    yield from pairs()
    return
   def hh(z,u):return -132*u+66-55*u*z+15*z**2-(3*u+5)*z**11
   for g,e in (x*hh(x,x)).factor()[1]:
    K=fq_default_ctx(modulus=g,var='t') if g.degree()>1 else fq_default_ctx(19,1,'t')
    u=K.gen() if g.degree()>1 else K(-int(g[0]))
    yield K,u,None,K.one(),e
  def form(z,u,v,w):
   if r==11:return H(z,u,v,w)
   return -132*u+66-55*u*z+15*z**2-(3*u+5)*z**11
  degrees=[]
  for K,u,v,w,e in orbits():
   mod=None
   P=fq_default_poly_ctx(K);z=P.gen();T=form(z,u,v,w)
   assert T.degree()==11 and T(1)==0
   d=K.degree();degrees.append(d)
   fac=T.factor()[1]
   n=d*lcm(*(g.degree() for g,k in fac))
   if n>150:
    assert d==107
    mod=next(g for g,k in fac if g.degree()==8)
    assert mod.is_irreducible()
    u,v,w=P([u]),P([v]),P([w])
    R=[P.zero(),P.one(),u,v]
    a=z
    for _ in range(8):
     R.append(a)
     a=a.pow_mod(19**107,mod)
    assert all(a!=b for a,b in combinations(R,2))
    assert all(H(t,u,v)%mod==0 for t in R[1:])
    double=[]
   else:
    F=fq_default_ctx(19,n,'a');P=fq_default_poly_ctx(F)
    t=P([int(c) for c in K.modulus().coeffs()]).roots()[0][0]
    def ev(a):return sum(int(c)*t**i for i,c in enumerate(a.to_list()))
    u,w=ev(u),ev(w)
    if r==11:v=ev(v)
    T=form(P.gen(),u,v,w)
    roots=T.roots()
    assert T(0)!=0 or (w==0 and T.derivative()(0)==0)
    R=[a for a,b in roots];double=[a for a,b in roots if b==2]
    assert len(R)+len(double)==11
    if 0 not in R:R.append(F.zero())
   for idx in done:
    J=Js[idx]
    if min(J)!=r:continue
    D=expansion(J);V=V5[idx]
    recurse({8:w,9:u} if r==10 else {8:w,9:u,10:v})
  print('r',r,'orbit degrees',sorted(degrees))
 print('middle indices',done,'series calls by index and degree',stats)
 return done
