from probe import *
from p17m7 import Epoly
from flint import *
def deep(S):
 z=fmpz_mod_poly_ctx(19).gen()
 H=15+16*z+2*z**3+5*z**4
 F=fq_default_ctx(19,3,'t');P=fq_default_poly_ctx(F)
 R=[F.zero()]+[a for a,e in (15+16*P.gen()+2*P.gen()**3+5*P.gen()**4).roots()]
 for i in [4,10]:
  J=Js[i];E=Epoly(19,J,[])
  L={m[0]:c%19 for m,c in E.items() if len(m)==1 and c%19}
  k,l=sorted(set(L)-{10})
  assert len(R)==5 and [(a,b) for a,b in product(R,repeat=2) if L[10]+L[k]*a+L[l]*b==0]==[(1,1)]
  assert i==10 or not any(t[0]==t[1]==t[3]==t[k-7]==t[l-7] and t[2]==0 for t in S[i])
  if i==4:continue
  B={19:-1,20:1}
  for j in range(18,6,-1):B[j]=-sum(C(20-j,k-j)*B[k] for k in range(j+1,21)) if j in J else 0
  c=-11*B[11]*pow(2*B[12],-1,19)%19
  assert c==8 and not any(E[()]//19+c*(L[10]+L[k]*a+L[l]*b)==0 for a,b in product(R,repeat=2))
  q=fmpz_poly([0,1]);b={19:-1,20:1}
  for j in range(18,6,-1):
   y=1 if j in J else 0 if j in [9,13] else q
   b[j]=-sum(C(20-j,k-j)*b[k]*y**(k-j) for k in range(j+1,21))
  def g(z):return sum(C(20,j)*b[j]*z**(j-7) for j in b)
  assert g(q).gcd(g(1))==1
if __name__=='__main__':
 from seek11 import sv
 deep(sv())
