if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
from math import gcd
M=200000
om=[0]*(M+1)
for p in range(2,M+1):
 if not om[p]:
  k=p
  while k<=M:
   for j in range(k,M+1,k):om[j]+=1
   k*=p
for h in (1,2):
 for bound in (1,2):
  record=0;fail=[]
  for n in range(3,M+1,2):
   for p in range(3,n//h+1,2):
    if om[p]==1 and (n-h*p)%(3-h)==0 and (n-h*p)//(3-h)>1 and om[(n-h*p)//(3-h)]<=bound and n%p:
     if p>record:record=p;at=n
     break
   else:fail.append(n)
  print('h',h,'bound',bound,'exceptions',fail,'max least p',record,'at',at)
  assert fail==([3,5] if h==1 else [3,5,7,9,15]), (h,bound,fail)
  assert (record,at)=={(1,1):(829,189947),(1,2):(97,114623),(2,1):(307,158173),(2,2):(43,159619)}[(h,bound)]
