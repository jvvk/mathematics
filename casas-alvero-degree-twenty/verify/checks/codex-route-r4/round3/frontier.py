"""Concrete leading data at seven. No lifting claim."""
from math import comb as C
from flint import fmpz_poly
from initial import scaled,gb,singular
q=fmpz_poly([0,1]);J=(11,12,15,16,17)
b={20:1,19:-1}
for i in range(18,6,-1):
 y=1 if i in J else 0 if i==9 else q
 b[i]=-sum(C(20-i,j-i)*b[j]*y**(j-i) for j in range(i+1,21))
E=sum(C(20,i)//19*b[i] for i in range(7,19))-1
g=sum(C(20,i)*b[i]*q**(i-7) for i in b)
h=[C(20,i)//19*int(b[i][11-i])*pow(int(b[11][0]),-1,19)%19 for i in range(7,12)]
print('low h',h,'E0/19, E1, E2 mod 19',int(E[0])//19%19,int(E[1])%19,int(E[2])%19)
assert h==[15,16,0,2,5] and sum(h)%19==0
assert int(E[0])%361==3*19 and int(E[1])%19==0 and int(E[2])%19==7
a=-3*pow(7,-1,19)%19
print('q^2/19 residue',a,'exact gcd',g.gcd(E))
assert g.gcd(E)==1
for r in range(8,11):
 for j in range(7,r):
  head,e=scaled(19,r,j,7)
  assert singular(head+gb(e+['a','D']))=='0'
 print('no D=0 solution at r',r)

J=(7,8,10,16,17)
def data(k0):
 b={20:fmpz_poly([1]),19:fmpz_poly([-1])}
 for k in range(18,6,-1):
  y=1 if k in J else q if k==k0 else 0
  b[k]=-sum(C(20-k,i-k)*b[i]*y**(i-k) for i in range(k+1,21))
 return b,sum(C(20,k)//19*b[k] for k in range(7,19))-1
b,E=data(13)
assert E[0]%19==0 and b[7][0]%19==0 and b[8][0]%19==14
print('J',J,'B mod 19',[int(b[k][0])%19 for k in J])
for k in range(7,19):
 if k in J:continue
 B,F=data(k)
 print(k,'linear b7 and E',int(B[7][1])%19,int(F[1])%19)
print('y13=q, coefficients of b7 and E',[(int(b[7][i])%19,int(E[i])%19) for i in range(4)])
from initial import labels
assert (1,(1,1,0,1,0,0,1,0,0,1,1,0)) in labels(7)
print('5 label verified')
