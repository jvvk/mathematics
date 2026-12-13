from probe import *
from flint import *
def lower(J):
 # y8,y9=0. y7=17q*u, y10=q=17r, y11=q*v. y15=17q*w
 def ev(r,v,u,w):
  q=17*r
  b={20:1,19:-1,18:1,17:-1,16:1-36*289}
  for k in [15,14,13,12]:b[k]=-sum(C(20-k,i-k)*b[i]*(1 if k!=15 else 17*q*w)**(i-k) for i in b)
  for k in [11,10]:b[k]=-sum(C(20-k,i-k)*b[i]*(v if k==11 else 1)**(i-k)*q**max(i-12,0) for i in b)
  def A(i):return C(20,i)//17*b[i]*q**max(i-12,0)
  b[7]=-sum(C(13,i-7)*b[i]*(17*u)**(i-7)*q**max(i-12,0) for i in b)
  def h(z):return sum(A(i)*z**(i-7) for i in b if i<17)
  E=sum(C(20,i)*b[i]*q**max(12-i,0) for i in b)//17
  return h(1),h(v),E
 for k in range(1,17):
  if (16+15*k+8*12)%17==0:break
 # b10/(q^2 b12)=90*(-3)-45, b11/(q b12)=27
 u=-16*(90*(-3)-45)*pow(152*27,-1,17)%17
 print('u',u,k)
 base=ev(12,-3+k*17,u,0)
 hits=0
 for r0,v0 in product(range(17),repeat=2):
  r,v=12+17*r0,-3+k*17+289*v0
  a,b,e=ev(r,v,u,0)
  if a%4913 or b%4913:continue
  t=ev(r,v,u,1)[2]-e
  print(r,v,e%4913,t%4913)
  w= -e//289*pow(t//289,-1,17)%17
  assert w and (w**3-u**3)%17
  assert (r,v)==(182,4417)
  hits+=1
 assert hits==1
