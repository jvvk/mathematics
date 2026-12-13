from probe import *
from flint import *
J=Js[13]
def other():
 F=fq_default_ctx(17,2,'t');u=F(3).sqrt();R=[F.zero(),F.one(),1+u,1-u]
 for y in product(R,repeat=6):
  Y=dict(zip([7,8,9,10,11,14],y))
  b={20:F.one(),19:-F.one(),18:F.zero(),17:F(2)}
  for k in range(16,6,-1):
   b[k]=-sum(C(20-k,i-k)*b[i]*Y.get(k,F.one())**(i-k) for i in b)
  if sum(C(20,i)//17*b[i] for i in range(7,17))+sum((C(20,i)-C(3,i-17))//17*b[i] for i in range(17,21))==0:
   r=next((k for k in range(7,17) if b[k]!=0),0)
   print('r',r,'labels',*[R.index(a) for a in y])
if __name__=='__main__':
 print(list(table(J)));other()
from p17m7 import Epoly
for I,d,b in table(J):
 U=[k for k in I if k not in J]
 E=Epoly(17,I,U)
 print(I,d,b,[(m,c%17) for m,c in E.items() if len(m)<=2 and c%17])
