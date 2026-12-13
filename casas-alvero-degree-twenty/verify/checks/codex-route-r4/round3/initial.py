from arithmetic8 import *
def labels(m):
 for c in (0,1):
  for t in product(*[(1,-1) if i==10 else (0,) if i==15 else (0,1,-1) for i in range(m,19)]):
   b={20:1,19:-c,15:0,10:-1}
   for k in reversed(range(m,19)):
    if k not in b:b[k]=-sum(C(20-k,i-k)*b[i]*t[k-m]**(i-k) for i in range(k+1,21))%5
   s=t[10-m]
   if (1+3*b[16]+s*b[17]+b[18]-3*c*s-sum(C(20,k)//5*b[k]*s**(10-k) for k in range(m,10)))%5:continue
   yield c,t
def cases(m):
 S=list(labels(m))
 print('m',m,'labels',len(S),flush=True)
 V=Counter()
 for c,t in S:
  mask=sum(1<<i for i,a in enumerate(t) if a==c)
  V[mask]+=1
 n=0;js=[]
 for d in range(20-m):
  for J in combinations(range(m,19),d):
   b={19:-1,20:1}
   for k in reversed(range(m,19)):b[k]=-sum(C(20-k,i-k)*b[i] for i in range(k+1,21)) if k in J else 0
   if sum(C(20,i)*b[i] for i in b)%361:continue
   n+=1
   mask=sum(1<<(k-m) for k in J)
   if not any(x&mask==mask for x in V):continue
   r=min(i for i in J if b[i]%19)
   js.append((J,r))
 print('19',n,'after 5',len(js),Counter((r,min(J)) for J,r in js),flush=True)
 return S,js
if __name__=='__main__':
 S,js=cases(7)
 for J,r in js:
  print(J,r)
