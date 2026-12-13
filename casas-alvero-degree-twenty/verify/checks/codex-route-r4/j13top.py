from probe import *
from flint import *
def test():
 F=fq_default_ctx(17,2,'t');u=F(3).sqrt();P=fq_default_poly_ctx(F);x=P.gen()
 K=[F.zero(),F.one(),1+u,1-u]
 from projective import ex
 n=0
 for y in product(range(4),repeat=6):
  if y[3]==1:continue
  Y=dict(zip([7,8,9,10,11,14],y))
  U=[k for k in Y if not Y[k]]+[18]
  def E(Y,z):
   b={20:1,19:-1,18:2*z-z*z,17:2-3*(2*z-z*z)}
   for k in range(16,6,-1):
    b[k]=-sum(C(20-k,i-k)*b[i]*Y.get(k,1)**(i-k) for i in b)
   return sum(C(20,i)//17*b[i] for i in range(7,17))+sum((C(20,i)-C(3,i-17))//17*b[i] for i in range(17,21))
  y0={k:K[a] for k,a in Y.items()}
  if E(y0,0)!=0:continue
  n+=1
  b={20:1,19:-1,18:0,17:2}
  for k in range(16,6,-1):b[k]=-sum(C(20-k,i-k)*b[i]*y0.get(k,1)**(i-k) for i in b)
  assert b[7]!=0
  assert y[0]!=0
  a=[E({**y0,k:x},0)[1] for k in U[:-1]]+[E({k:a+(1-a)*x if a!=0 else x*0 for k,a in y0.items()},x)[1]]

  assert len(a)<=2 and all(b!=0 for b in a)
  if len(a)==2:assert a[0]**10!=a[1]**10
  ids=sorted(set(y)-{0,1})
  ex(Js[13],[ids.index(i)+1 if i>1 else i-1 for i in y]+[-1])
 print("cases",n);assert n==18
