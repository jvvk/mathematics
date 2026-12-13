from probe import *
from p17m7 import Epoly
from flint import fmpz_mod_poly_ctx
def split(J):
 assert J==(7,8,10,16,17)
 slots=[9,15,18]
 D=Epoly(19,J,[])
 def coeff(n):
  b={19:-1,20:1};d={19:0,20:0}
  for k in range(18,6,-1):
   b[k]=-sum(C(20-k,l-k)*b[l] for l in range(k+1,21)) if k in J else 0
   d[k]=-sum(C(20-k,l-k)*d[l] for l in range(k+1,21)) if k in J else 0
   if k==n:
    l=min(i for i in (*J,19) if i>k)
    d[k]=-C(20-k,l-k)*b[l]
  assert b[7]%361==133 and b[8]%19==14
  return d[7]%19
 assert [coeff(k) for k in slots]==[13,15,18]
 assert {m:c%19 for m,c in D.items() if len(m)<=1 and c%19}=={(9,):17,(15,):18,(18,):3}
 hs='ring R=19,(z,x9,x15,x18),dp;poly h=14*(13*x9+15*x15+18*x18)-14*z;poly H=h-subst(h,z,1)*z^12;'
 for k in slots:
  eq=['z','17*x9+18*x15+3*x18']+['x'+str(j)+'-'+str(int(k==j)) if j<=k else f'x{j}*subst(H,z,x{j})' for j in slots]
  s=hs+gb(eq)
  if k==9:s+='reduce(x15-1,I);reduce(x18-1,I);'
  assert singular(s).splitlines()==(['1','0','0'] if k==9 else ['0'])
 x=fmpz_mod_poly_ctx(19).gen();H=17-14*x-3*x**12
 A=collect(D,{15:9,18:9})
 assert H.derivative()(1)!=0 and (H*x).gcd(sum(c*x**m.count(14) for m,c in A.items() if len(m)==2))==1
 for i,j,k in product(range(2),repeat=3):
  a=13*i+15*j+18*k-1
  b=17*i+18*j+3*k
  assert a%19
  for n in [14,13,12,11]:
   if i==j==k and n==11:continue
   assert (D[(n,)*(16-n)]*a-coeff(n)*b)%19
  if i==j==k:continue
  assert D[()]%361==0 and b%19
 print('determinants checked')
 from res import end
 end(J)
if __name__=='__main__':split(Js[5])
