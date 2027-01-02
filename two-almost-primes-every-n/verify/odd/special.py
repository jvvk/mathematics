if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
# odd m, squarefree, coprime to p
B=200000
om=[0]*(B+1); sf=[True]*(B+1)
pr=[]
for p in range(2,B+1):
 if not om[p]:
  if p>2:pr.append(p)
  k=p
  while k<=B:
   for j in range(k,B+1,k):
    om[j]+=1
    if k>p:sf[j]=False
   k*=p
for lo in (1,2):
 record=0;fail=[]
 for n in range(3,B,2):
  for p in pr:
   if p>=n:fail.append(n);break
   m=(n-p)//2
   if m>=lo and m%2 and sf[m] and om[m]<=2 and n%p:
    if p>record:record,at=p,n
    break
  else:fail.append(n)
 assert fail==([3] if lo==1 else [3,5,7,9,15])
 print('minimum m',lo,'exceptions',fail,'max least p',record,'at',at)
