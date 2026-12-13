from arithmetic8 import *
from fractions import Fraction
def forms(k,u,w):
 b={k:1}
 z={8:1,9:u,10:1,11:w}
 for i in range(11,7,-1):
  b[i]=-sum(C(20-i,j-i)*b[j]*z[i]**(j-i) for j in b)
 return [sum(C(20,j)//19*b[j]*t**(j-8) for j in b) for t in (1,u,w)]
f=forms(12,3,-1)
U=[(x-y)//19%19 for x,y in zip(forms(12,22,-1),f)]
W=[(x-y)//19%19 for x,y in zip(forms(12,3,18),f)]
B=[x%19 for x in forms(13,3,-1)]
print(f,U,W,B)
J=(12,13,15,16,17)
b={19:-1,20:1}
for k in range(18,7,-1):b[k]=-sum(C(20-k,j-k)*b[j] for j in range(k+1,21)) if k in J else 0
ratio=b[13]*pow(b[12],-1,19)%19
print(ratio)
for i,j,q in product(range(19),repeat=3):
 if all((x*i+y*j+t//19+q*ratio*a)%19==0 for x,y,t,a in zip(U,W,f,B)):
  print('sol',i,j,q,[(x,y) for x,y in product([0,1,3,4,-1],repeat=2) if (1+q*(-10+4*x+5*y))%19==0])
def eval19(u,w,q,x,y):
 z={8:1,9:u,10:1,11:w,14:x,18:y}
 b={20:1,19:-1}
 for k in range(18,7,-1):
  b[k]=-sum(C(20-k,j-k)*b[j]*(1 if k in J else z[k]**(j-k)*q**(max(0,j-12)-max(0,k-12))) for j in range(k+1,21))
 def H(t):return sum(C(20,i)//19*b[i]*q**max(0,i-12)*t**(i-8) for i in range(8,19))
 return [H(1),H(u),H(w),H(x) if x else 0,H(y) if y else 0],H(1 if False else 1) if False else sum(C(20,i)//19*b[i]*q**max(0,12-i) for i in range(8,19))-1
for x,y in [(4,0),(-1,4)]:
 u,w,q=3+8*19,-1+9*19,3*19
 f,E=eval19(u,w,q,x,y)
 print([v%6859 for v in f],E%6859)
 for i,j,k in product(range(19),repeat=3):
  if all((t//361+b[12]*(i*a+j*c+k*ratio*d))%19==0 for a,c,d,t in zip(U,W,B,f)):
   print(i,j,k)
   for r,s in product(range(19),[0] if not y else range(19)):
    g,T=eval19(u+361*i,w+361*j,q+361*k,x+19*r,y+19*s)
    if all(t%361==0 for t in g):print(r,s,T%6859,T//361%19)
