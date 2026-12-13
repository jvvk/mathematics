from probe import *
from series import matrixsolve
def lift(P,J,Y,d,R,double,V,E):
 F=P.base_field();q=P.gen();one=P.one();zero=P.zero();r=min(J)
 def calc(Z,n):
  b={20:one,19:-one}
  for k in range(18,6,-1):
   if k in J:b[k]=-sum(C(20-k,i-k)*b[i] for i in range(k+1,21))
   elif k not in Z or Z[k]==0:b[k]=zero
   else:b[k]=-sum(C(20-k,i-k)*(b[i]*Z[k]**(i-k)*q**(max(0,i-r)-max(0,k-r))).truncate(n) for i in range(k+1,21) if max(0,i-r)-max(0,k-r)<n)
  A=[(C(20,i)//19*b[i]*q**max(0,i-r)).truncate(n) for i in range(7,19)]
  G=[((20-q)*a).truncate(n) for a in A]+[-20*sum(A),q*sum(A)]
  err=-one+sum(C(20,i)//19*b[i]*q**max(0,r-i) for i in range(7,19))
  def ev(z,div=False):
   val=zero
   if div:
    t=zero
    for a in G[:0:-1]:
     t+=a;val=(val*z+t).truncate(n)
   else:
    for a in G[::-1]:val=(val*z+a).truncate(n)
   return val
  return ev,err
 Z={k:P([a]) for k,a in Y.items()}
 assert all(k in Y or k in J or min(i for i in (*J,19) if i>k)-k>d for k in range(7,19))
 dbl=[k for k in Y if Y[k] in double and Y[k]!=1]
 if dbl:
  assert Y[8]==Y[9]==0 and d==1
  G,_=calc(Z,3)
  opts=[]
  for k in dbl:
   a=G(Z[k])[1];b=G(Z[k]+q)[2]-G(Z[k])[2]- (G(Z[k]+q)[2]-G(Z[k]-q)[2])/2
   assert a!=0 and b!=0
   opts.append(-a/b)
  # square root may need a quadratic extension. use ratios over F19
  assert all(F(int(a))==a for a in opts)
  from flint import fq_default_ctx,fq_default_poly_ctx
  K=fq_default_ctx(19,2,'b');x=fq_default_poly_ctx(K).gen()
  vec=[(x*x-int(a)).roots() for a in opts]
  assert all(len(v)==2 for v in vec)
  if any(sum(E[(k,)]*a for k,(a,e) in zip(dbl,t))==0 for t in product(*vec)):
   raise AssertionError((J,Y,opts))
  return
 def extend(Z,d):
  new=[k for k in range(7,19) if k not in Z and k not in J and min(i for i in (*J,19) if i>k)-k<=d+1]
  for vals in product(R,repeat=len(new)):
   W={**Z,**{k:P([a]) for k,a in zip(new,vals)}}
   if calc(W,d+2)[1].truncate(d+2)!=0:continue
   assert d<6
   lift(P,J,{k:v[0] for k,v in W.items()},d+1,R,double,V,E)
 def solve(div):
  active=[k for k in Y if k!=7 and Y[k]!=0 and (Y[k]!=1 or k in div)]
  def eq(W):
   G,_=calc(W,d+2)
   return [G(W[k],k in div) for k in active]
  W=Z.copy()
  g=eq(W)
  assert all(a[0]==0 for a in g)
  cols=[[a[1]-b[1] for a,b in zip(eq({**Z,k:Z[k]+q}),g)] for k in active]
  for l in range(1,d+1):
   delta=matrixsolve(list(zip(*cols)),[-a[l] for a in g])
   for k,a in zip(active,delta):W[k]+=a*q**l
   g=eq(W)
   assert all(a.truncate(l+1)==0 for a in g)
  extend(W,d)
 sp=[k for k in Y if k!=7 and Y[k]==1 and 1 in double]
 for bits in product(range(2),repeat=len(sp)):
  solve({k for k,a in zip(sp,bits) if a})
