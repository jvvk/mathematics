from initial import *
from flint import fmpz_mod_poly_ctx
S=[(c,t) for c,t in labels(7) if t[1]==t[2]==0 and t[0]!=0]
x=fmpz_mod_poly_ctx(19).gen()
def E(J,Y):
 b={20:1,19:-1}
 for i in range(18,6,-1):
  a=1 if i in J else x*Y.get(i,0)
  b[i]=-sum(C(20-i,j-i)*b[j]*a**(j-i) for j in range(i+1,21))
 return sum(C(20,i)//19*b[i] for i in range(7,19))-1
for J in [(10,11),(10,12),(10,11,12,16,18),(10,11,13,17,18),(10,12,13,16,17),(10,12,13,17,18),(10,11,12,13,16,17),(10,11,13,14,16,18)]:
 V=[t for c,t in S if all(t[k-7]==c for k in J)]
 print(J,len(V))
 W=[k for k in range(10,19) if k not in J and k+1 in (*J,19)]
 L=[int(E(J,{k:1})[1])%19 for k in W];print(W,L)
 for z in product([0,1,2,3,7,11,14],repeat=len(W)):
  if sum(a*b for a,b in zip(L,z))%19 or not set(z)&{2,3,14}:continue
  Y={7:1,8:0,9:0,**dict(zip(W,z))}
  if Y.get(16,1)==0:continue
  T=[t for t in V if all((a!=0 or t[i-7]==0) and all(a!=b or a in (2,3,14) or t[i-7]==t[j-7] for j,b in Y.items()) for i,a in Y.items())]
  if T:print('candidate',Y,T[0]);break
