from initial import *
from flint import fmpz_poly
from math import comb as C
def exact(J,Y):
 X=fmpz_poly([0,1]);b={19:-1,20:1}
 for k in range(18,6,-1):
  y=1 if k in J else X if Y[k] else 0
  b[k]=-sum(C(20-k,j-k)*b[j]*y**(j-k) for j in range(k+1,21))
 def g(z):return sum(C(20,j)*b[j]*z**(j-7) for j in range(7,21))
 return g(1).gcd(g(X))

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from math import lcm
assert __debug__
def orbits(r):
 A=fmpz_mod_poly_ctx(19);x=A.gen()
 def H(z,u):
  if r==7:return 1-z**12
  if r==8:return 8-z-7*z**12
  return (8*u+4)*z**12+5*z*z-7*z*u-u-9
 for g,e in ((x*H(x,x)) if r==9 else x).factor()[1]:
  K=fq_default_ctx(modulus=g,var='t') if g.degree()>1 else fq_default_ctx(19,1,'t')
  u=K.gen() if g.degree()>1 else K(-int(g[0]))
  assert e==1
  n=g.degree()*lcm(*(p.degree() for p,k in H(fq_default_poly_ctx(K).gen(),u).factor()[1]))
  F=fq_default_ctx(19,lcm(n,2),'a');P=fq_default_poly_ctx(F)
  u=P([int(t) for t in g.coeffs()]).roots()[0][0]
  T=H(P.gen(),u);roots=T.roots()
  assert T.degree()==12 and T(0)!=0 and sum(k for z,k in roots)==12
  assert all(k==1 or (r==9 and u==12 and z==2 and k==2) for z,k in roots)
  R=[F.zero(),F.one()]+[z for z,k in roots if z!=1]
  yield F,P,R,u
def solve(J,r,orb,V):
 F,P,R,u=orb;q=P.gen();one=P.one();zero=P.zero()
 fixed={} if r==7 else {7:F.one()} if r==8 else {7:F.one(),8:u}
 double=2 if r==9 and u==12 else None
 e=2 if double else 1
 X=q;q=X**e
 W=[k for k in range(r,19) if k not in J]
 gap={k:min(t for t in (*J,19) if t>k)-k for k in W}
 B={19:-1,20:1}
 for k in range(18,6,-1):B[k]=-sum(C(20-k,i-k)*B[i] for i in range(k+1,21)) if k in J else 0
 assert B[r]%19
 def compatible(Y):
  if Y.get(10,1)==0 or Y.get(16,1)==0:return False
  return any(all((a!=0 or t[i-7]==0) and all(a!=b or a==double or t[i-7]==t[j-7] for j,b in Y.items()) for i,a in Y.items()) for t in V)
 def calc(Z,n):
  b={20:one,19:-one}
  for k in range(18,6,-1):
   if k in J:b[k]=-sum(C(20-k,i-k)*b[i] for i in range(k+1,21))
   elif k not in Z or Z[k]==0:b[k]=zero
   else:b[k]=-sum(C(20-k,i-k)*(b[i]*Z[k]**(i-k)*q**(max(0,i-r)-max(0,k-r))).truncate(n) for i in range(k+1,21) if max(0,i-r)-max(0,k-r)<n)
  A=[(C(20,i)//19*b[i]*q**max(0,i-r)).truncate(n) for i in range(7,19)]
  def G(z):return ((20-q)*sum(a*z**i for i,a in enumerate(A) if a!=0)-(20-q*z)*z**12*sum(A)).truncate(n)
  err=-one+sum(C(20,i)//19*b[i]*q**max(0,r-i) for i in range(7,19))
  return G,err
 def rec(Y,Z,d):
  if not any(a!=0 for a in Y.values()) and len(Y)==19-7-len(J):
   assert sum(C(20,k)*B[k] for k in B)!=0
   return
  if d==19-r:
   if all(a==0 or a==1 for a in Y.values()) and r==7:
    assert exact(J,Y)==1
    print('exact gcd 1',J,Y,flush=True)
    return
   return ('precision',Y)
  if double in Y.values():
   indices=[i for i,a in Y.items() if a==double]
   for bits in product([0,1],repeat=len(indices)-1):
    result=step(Y,d,dict(zip(indices,(0,)+bits)))
    if result:return result
   return
  return step(Y,d,{})
 def step(Y,d,bits):
  Z={i:P([a]) for i,a in Y.items()}
  h0=C(20,7)//19 if r==7 else 7 if r==8 else -8*u-4
  for l in range(1,e*(d-1)+1+bool(bits)):
   if r==9 and u!=0:
    f=(8*X+4)*X**12+5*X*X-7*X*X-X-9
    dz=-calc(Z,l+1)[0](Z[8])[l]/(B[r]*f.derivative()(u))
    Z[8]+=X**l*dz
   G,_=calc(Z,l+1)
   for i,a in Y.items():
    if i in fixed or a==0 or i in bits:continue
    hp=F.zero() if r==7 else F(-1) if r==8 else 10*a-7*u
    Z[i]+=X**l*(-G(Z[i])[l]/(B[r]*(hp-12*h0*a**11)))
   if bits and l>=2:
    G,_=calc(Z,l+1)
    for i,bit in bits.items():
     if l==2:
      a=G(Z[i])[2];b=G(Z[i]+X)[2]-a
      assert b!=0
      if a==0:return ('higher-double',Y)
      roots=(b*X**2+a).roots()
      assert len(roots)==2
      Z[i]+=X*roots[bit][0]
     else:
      A=G(Z[i])[l]
      slope=G(Z[i]+X**(l-1))[l]-A
      Z[i]-=X**(l-1)*(A/slope)
   GG,_=calc(Z,l+1)
   assert all(a==0 or not GG(Z[i]) for i,a in Y.items())
  if e==2 and d>1:
   G,err=calc(Z,2*d)
   if err[2*d-1]!=0:return
  # At degree d, each fresh slot contributes independently.
  fresh=[k for k in W if gap[k]==d]
  def co(z):return calc(z,e*d+1)[1][e*d]
  c=co(Z)
  choices=[]
  for i in fresh:
   choices.append([(a,co({**Z,i:P([a])})-c) for a in R])
  def extensions():
   if not fresh:
    if c==0:yield ()
    return
   for prefix in product(*choices[:-1]):
    target=-c-sum(v for a,v in prefix)
    for a,v in choices[-1]:
     if v==target:yield tuple(b for b,w in prefix)+(a,)
  for vals in extensions():
   if not any(a!=0 for a in Y.values()) and next((a for a in vals if a!=0),F.one())!=1:continue
   y={**Y,**dict(zip(fresh,vals))}
   if not compatible(y):continue
   z={**Z,**{i:P([a]) for i,a in zip(fresh,vals)}}
   assert co(z)==0
   result=rec(y,z,d+1)
   if result:return result
  return None
 if compatible(fixed):return rec(fixed,{i:P([a]) for i,a in fixed.items()},1)
if __name__=='__main__':
 S,js=cases(7)
 orbs={r:list(orbits(r)) for r in [7,8,9]}
 left=[];stats=Counter()
 for i,(J,r) in enumerate(js):
  if r not in orbs or r!=min(J):
   left.append(J);continue
  V=[t for c,t in S if all(t[k-7]==c for k in J)]
  for orb in orbs[r]:
   res=solve(J,r,orb,V)
   if res:
    print('pending',i,J,res,flush=True)
    left.append(J);break
  else:
   stats[r]+=1
   print('excluded',i,J,flush=True)
 from p17m7 import more
 for J in more(S):left.remove(J)
 assert stats=={7:74,8:45,9:12} and len(left)==18
 print('excluded',stats,'remaining',len(left))
 for J in left:print(J)
 if __debug__:
  J=(11,12,15,16,17)
  assert J in left and (0,(1,1,0,1,0,0,1,1,0,0,0,1)) in S
  h,e=scaled(19,11,7,7)
  print('homogeneous obstruction',singular(h+'option(redSB);'+gb(e+['D','a'],True)))
