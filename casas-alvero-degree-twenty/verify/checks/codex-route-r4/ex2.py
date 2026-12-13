from q30 import *
from p17m7 import Epoly
def test2():
 for y in patterns17():
  d,dbl=info(y)
  if d or y[4]==0:continue
  for l in parts(y,dbl):test(y,l)
 F=fq_default_ctx(17,4,'a');x=fq_default_poly_ctx(F).gen()
 print('5th',[(a,11*a*a+4*a**5) for a in [F.zero()]+[z for z,e in (x**10-1).roots()] if (11*a*a+4*a**5)**2*40+7*7*2==0])
 y=[1,-6,0,-6,0]
 def eval2(t,q):
  b={12:1,13:12*q,14:B*q*q}
  for k in range(11,6,-1):b[k]=-sum(C(20-k,j-k)*b[j]*[1,t,0,t,0][k-7]**(j-k) for j in b)
  return [sum(C(20,k)//17*b[k]*z**(k-7) for k in b) for z in [1,t]]
 b={20:1,19:-1,18:1,17:-1,16:1,15:0}
 for i in [14,13,12]:b[i]=-sum(C(20-i,k-i)*b[k] for k in b)
 B=b[14]*pow(b[12],-1,17)%17
 print('B',b,B)
 for k in range(17):
  a=eval2(-6+k*x,x)
  if a[0][1]!=0:continue
  assert k==6 and B==14
  assert [z.truncate(3) for z in a]==[13*x**2,2*x**2] and [z//17%17 for z in eval2(-6,0)]==[4,7]
  assert [z[1] for z in eval2(-6+x,0)]==[12,14]
  assert (12*(7+2*9)-14*(4+13*9))%17==0 and (-18-36*9)%17
  break
 else:raise AssertionError
 D=sum(C(20,k)*k*(k-1)//2*b[k] for k in b)//17%17
 assert D==5 and all((-5*D-6*14*s)%17 for s in (1,-1))
 E=Epoly(17,[12,13,14,16],[12,13,16])
 assert {m:c%17 for m,c in E.items() if c%17 and any(k in (12,13,16) for k in m) and len(m)<=3}=={(13,13,15):9,(13,13):5,(12,13,13):4,(12,12,12):10,(11,13,13):3}
 assert not any(len(m)==1 and m[0] in (12,13,16) and c for m,c in E.items())
if __name__=='__main__':test2()
