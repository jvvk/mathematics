from arithmetic8 import *
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from cert12 import diagonals

def inner():
 E=Epoly(17,[12,13,14,16],[12,13,16])
 assert {m:c%17 for m,c in E.items() if c%17 and len(m)==1}=={(11,):6,(15,):11}
 assert all(c%17==0 for m,c in E.items() if len(m)==2 and len(set(m)&{12,13,16}) and any(i<=11 or i==15 for i in m))
 diagonals(17,collect(E,zeros=[12,13,16]))
 x=fmpz_mod_poly_ctx(17).gen()
 def h(k,z):
  b10=-C(10,k-10)*x**(k-10)
  b8=-C(12,k-8)-66*b10
  return C(20,8)//17*b8+C(20,10)//17*b10*z*z+C(20,k)//17*z**(k-8)
 M=x*x+6
 assert M.is_irreducible() and h(12,1)%M==0 and h(12,x)%M==0
 assert (h(12,1).derivative()*h(13,x)-h(12,x).derivative()*h(13,1))%M==10*x+7
 print('inner determinant 10x+7')
def seventeen(Js,V5):
 done=[2,10,11,15,16,17]
 for idx in done:
  J=Js[idx];assert 18 in J
  rows=[]
  for t in product(*[[1] if i in J else [0,1] for i in range(8,17)]):
   I=[k for k in range(8,17) if t[k-8]]
   b={20:1,19:-1,18:1,17:-1}
   for k in range(16,7,-1):
    b[k]=-sum(C(20-k,j-k)*b[j] for j in range(k+1,21)) if k in I else 0
   if sum(C(20,k)*b[k] for k in b)%289:continue
   assert 17 in J and b[min(I)]%17
   d=sum(C(20,k)*b[k]*k for k in b)//17%17
   assert d
   rows.append((''.join(map(str,t)),d))
   if min(I)==12:
    assert I==[12,13,14,16] and b[13]%17
   else:
    assert min(I) in (8,9)
    outer(J,I,V5[idx])
  print('17 index',idx,len(rows),rows)
 inner()
 deep17()
 small_centroid(Js)
 return done
def outer(J,I,V):
 U=[k for k in I if k not in J];W=[k for k in range(8,17) if k not in I]
 E=Epoly(17,I,U)
 r=min(I);n=17-r
 def H(z):
  a=C(20,8)//17;b=C(20,9)//17
  return 1-z**9 if r==8 else b*z-12*a-(b-12*a)*z**9
 F=fq_default_ctx(17,1,'a');P=fq_default_poly_ctx(F)
 from math import lcm
 fac=H(P.gen()).factor()[1];d=lcm(*(g.degree() for g,e in fac))
 F=fq_default_ctx(17,d,'a');P=fq_default_poly_ctx(F)
 R=[F.zero(),F.one()]+[a for a,e in H(P.gen()).roots() if a!=1]
 assert len(R)==10 and H(P.gen()).degree()==9 and H(0)%17 and H(1)%17==0
 def rec(Y,sign):
  if not any(all(a!=0 or t[i-8]==0 for i,a in Y.items()) and all(a!=b or t[i-8]==t[j-8] for i,a in Y.items() for j,b in Y.items()) and all(a!=b or t[i-8]==t[j-8] for i,a in sign.items() for j,b in sign.items()) for t in V):return
  ren={i:min(j for j,b in Y.items() if a==b) for i,a in Y.items()}
  ren.update({i:min(j for j,b in sign.items() if a==b) for i,a in sign.items()})
  A=collect(E,ren,[i for i,a in Y.items() if a==0])
  A={m:c%17 for m,c in A.items() if c%17}
  def wt(m):return sum(n if i in U else 2 for i in m)
  d=min(map(wt,A),default=99)
  if d>=n:
   assert d==n and n==9 and Y=={13:F.zero()}
   assert sum(c*sign[m[0]] for m,c in A.items() if wt(m)==d)%17
   return
  B={m:c for m,c in A.items() if wt(m)==d}
  new=sorted({k for m in B for k in m if k not in Y})
  def ev(Z):return sum(c*prod(Z[i] for i in m) for m,c in B.items())
  if not new:
   assert ev(Y)!=0
   return
  opts=[R]*len(new)
  if not any(a!=0 for a in Y.values()):opts[0]=R[:2]
  for vec in product(*opts):
   Z={**Y,**dict(zip(new,vec))}
   if ev(Z)==0:rec(Z,sign)
 for signs in product([1,-1],repeat=len(U)-1):
  rec({8:F.one()} if r==9 else {},dict(zip(U,(1,)+signs)))

def small_centroid(Js):
 F=fq_default_ctx(17,2,'a');z=fq_default_poly_ctx(F).gen()
 R=[F.zero()]+[a for a,b in (z**3-1).roots()]
 assert len(R)==4
 def err(b):
  return sum((C(20,k)-(C(3,k-17) if k>=17 else 0))//17*b[k] for k in b)
 for idx in (15,16,17):
  J=Js[idx];hits=[]
  for t in product(*[[F.zero()] if i in J else R for i in range(8,17)]):
   b={20:F.one(),19:F.zero(),18:F.zero(),17:-F.one()}
   for k in range(16,7,-1):
    b[k]=-sum(C(20-k,i-k)*b[i]*t[k-8]**(i-k) for i in range(k+1,21))
   if err(b)==0:
    hits.append(t)
    assert b[9]!=0
  print('small centroid at 17',idx,hits)
  assert hits==([(0,1,0,0,0,0,0,0,0)] if idx==15 else [])
 X=fmpz_mod_poly_ctx(17).gen()
 for u,v in product(range(3),repeat=2):
  b={19:-X,20:1}
  for k in range(18,7,-1):
   a=X if k in Js[15] else 1 if k in (9,17) else u*X if k==12 else v*X
   b[k]=-sum(C(20-k,i-k)*b[i]*a**(i-k) for i in range(k+1,21))
  assert err(b).truncate(3)==(5-6*v+3*v*v)*X**2
 assert (X*(3*X-180+177*X**9)).gcd(5-6*X+3*X**2)==1

def deep17():
 from flint import fmpz_poly
 def h(k,z,u):
  B=-C(10,k-10)*u**(k-10)
  return C(20,8)//17*(-C(12,k-8)-66*B)+C(20,10)//17*B*z*z+C(20,k)//17*z**(k-8)
 x=fmpz_mod_poly_ctx(17).gen()
 t=fmpz_poly([0,1]);M=t*t+6
 def red(a):return sum(int(c)*x**i for i,c in enumerate(a.coeffs()))
 b={20:1,19:-1,18:1,17:-1}
 for i in range(16,7,-1):b[i]=-sum(C(20-i,k-i)*b[k] for k in range(i+1,21)) if i in [12,13,14,16] else 0
 r=b[13]*pow(b[12],-1,17)%17
 E=Epoly(17,[12,13,14,16],[12,13,16])
 assert E[()]%289==12*17
 assert {m:c%17 for m,c in E.items() if c%17 and len(m)==2 and min(m)>=12 and 15 not in m}=={(13,13):5}
 for z,i in [(1,0),(t,1)]:
  a=h(12,z,t)%M
  assert all(int(c)%17==0 for c in a.coeffs())
  assert sum((int(c)//17)*x**k for k,c in enumerate(a.coeffs()))==[0,16][i]
  assert red(h(12,z,t).derivative()%M)==[12*x,11*x][i]
  assert red(h(13,z,t)%M)*r==[4*x+16,11*x+2][i]
 q=8*x+3
 assert (12*x*(16+q*(11*x+2))-11*x*q*(4*x+16))%(x*x+6)==0
 for z in [0,1,-1,x,-x]:
  for i in (0,30):assert (12-i-6*q*z)%(x*x+6)!=0
 print('deep 17: q/17=8x+3, no centroid cancellation')
