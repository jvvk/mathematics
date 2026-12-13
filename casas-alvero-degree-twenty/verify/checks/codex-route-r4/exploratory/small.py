from probe import *
from flint import *
F=fq_default_ctx(17,2,'t');P=fq_default_poly_ctx(F);x=P.gen()
T=[F.zero(),F.one()]+[a for a,k in ((x-1)**2-3).roots()]
def small18(J):
 for t in product(*[[F.one()] if k in J else T for k in range(7,17)]):
  b={20:1,19:-1,18:0,17:F(2)}
  for i in range(16,6,-1):
   b[i]=-sum(C(20-i,k-i)*b[k]*t[i-7]**(k-i) for k in range(i+1,21))
  if sum(C(20,k)//17*b[k] for k in range(7,17))+(1-20+2*C(20,17))//17==0:yield t,b
if __name__=='__main__':
 print(T)
 for i in [5,8,10,13,15]:
  J=Js[i]
  V=list(small18(J))
  print(i,J,'large', [(I,d,a) for I,d,a in table(J)],'small',len(V),Counter((min(k+7 for k,a in enumerate(t) if a!=0),b[7]!=0) for t,b in V))
