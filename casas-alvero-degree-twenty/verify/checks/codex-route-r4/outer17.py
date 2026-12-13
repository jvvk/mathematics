from probe import *
from flint import *
J=Js[17]
def evals(Y,q):
 b={20:1,19:-1}
 for k in range(18,6,-1):
  y=1 if k in J else q*Y[k]
  b[k]=-sum(C(20-k,i-k)*b[i]*y**(i-k) for i in range(k+1,21))
 E=sum(C(20,i)//19*b[i] for i in range(7,19))-1
 def A(z):return sum(C(20,i)//19*b[i]*(q*z)**(i-7) for i in range(7,19))
 def G(z):return (20-q)*A(z)-(20-q*z)*z**12*A(1)
 return b[7],E,G
def outer():
 F=fq_default_ctx(19,2,'t');P=fq_default_poly_ctx(F);q=P.gen()
 R=[a for a,e in (q**12-1).roots()]
 assert len(R)==12
 stats=Counter()
 for a,b,c,d in product(R,R,[F.zero()]+R,[F.zero()]+R):
  if a!=1 or a==d or b==d:continue
  if 18*a+11*b+7*c+2*d!=0:continue
  m=10*a+14*b+4*c+10*d
  Y={8:P.one(),10:P([b]),12:P([c]),18:P([d]),17:P.zero()}
  if m==0:
   # lambda=q^2/b7. perturbations to first order in lambda
   def h(z):return 144*z+60*z*z
   def co(z):return (h(z)-z**12*h(1))/(14*12*z**11) if z!=0 else F.zero()
   assert 11*co(b)+7*co(c)+2*co(d)!=0;continue
  stats['weighted']+=1
  for t in R:
   if t==d:continue
   Z={**Y,17:P([t])}
   for n in range(1,4):
    B,E,G=evals(Z,q)
    for i in [10,12,17,18]:
     z=Z[i][0]
     if z!=0:Z[i]+=q**n*(G(Z[i])[n+1]/(14*m*12*z**11))
    B,E,G=evals(Z,q)
    assert all(z==0 or G(z).truncate(n+2)==0 for z in Z.values())
    if E[n+1]!=0:stats[n]+=1;break
   else:raise AssertionError(Z)
 print(stats)
if __name__=='__main__':outer()
