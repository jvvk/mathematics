from initial import *
from flint import fq_default_ctx,fq_default_poly_ctx
def small(J):
 F=fq_default_ctx(17,2,'a');z=fq_default_poly_ctx(F).gen()
 R=[F.zero()]+[a for a,b in (z**3-1).roots()]
 assert len(R)==4
 V=[]
 for t in product(*[[F.zero()] if i in J else R for i in range(7,17)]):
  b={20:F.one(),19:F.zero(),18:F.zero(),17:-F.one()}
  for k in range(16,6,-1):
   b[k]=-sum(C(20-k,i-k)*b[i]*t[k-7]**(i-k) for i in range(k+1,21))
  if sum(C(20,k)//17*b[k] for k in range(7,17))-(C(20,17)-1)//17==0:V.append(t)
 return V
def h(r,y):
 b={r:1}
 for i in reversed(range(7,r)):
  b[i]=-sum(C(20-i,k-i)*b[k]*y[i]**(k-i) for k in b)%19
 return [C(20,i)//19*b[i]%19 for i in range(7,r+1)]
def lin(J):
 b={19:-1,20:1}
 for k in range(18,6,-1):b[k]=-sum(C(20-k,i-k)*b[i] for i in range(k+1,21)) if k in J else 0
 L={}
 for i in range(7,19):
  if i in J:continue
  a={19:0,20:0}
  for k in range(18,6,-1):a[k]=-sum(C(20-k,j-k)*a[j] for j in range(k+1,21)) if k in J else -(k==i)*(20-k)*b[k+1]
  l=sum(C(20,i)//19*a[i] for i in a)%19
  if l:L[i]=l
 return L
if __name__=='__main__':
 for J in [(8,10,11,13,14,16,18),(9,10,11,13,14,16,18),(8,9,10,11,13,14,16,18)]:print(J,small(J))
 S,js=cases(7)
 for J,r in js:
  if r!=11 or min(J)!=11:continue
  L=lin(J);print('case',J,L)
  V=[t for c,t in S if all(t[k-7]==c for k in J)]
  for a in [(1,0,1,0),(1,0,-1,0),(1,1,0,1)]:
   y=dict(zip(range(7,11),a))
   G=h(r,y)
   R=[t for t in range(19) if sum(c*t**i for i,c in enumerate(G))%19==0]
   print(a,G,R)
   if a[-1]==0 and 0 not in R:continue
   for z in product(*[R+[0] for i in L if i>10]):
    Z={**y,**dict(zip([i for i in L if i>10],z))}
    if sum(L[k]*Z[k] for k in L)%19:continue
    good=[t for t in V if all((a!=0 or t[k-7]==0) and all((a-b)%19 or t[k-7]==t[j-7] for j,b in Z.items()) for k,a in Z.items())]
    if good:print(Z,len(good),good[0])
