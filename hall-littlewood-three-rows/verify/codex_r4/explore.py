from pathlib import Path
import sys,json,itertools
from functools import cache
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'compute'))
import hl
T,Q,Z,O=hl.X,hl.X+1,hl.ZERO,hl.ONE
@cache
def w(r):return Z if r<0 else O if r==0 else Q**(r-1)
@cache
def P2(a,b):
 if min(a,b)<0:return Z
 return sum((w(a-c)*w(c)*w(b-c) for c in range(min(a,b)+1)),Z)
@cache
def P3(a,b,c):
 if min(a,b,c)<0:return Z
 return sum((w(x)*w(y)*w(z)*w(a-x-z)*w(b-x-y-z)*w(c-y-z)
  for z in range(min(a,b,c)+1) for x in range(min(a-z,b-z)+1) for y in range(min(b-x-z,c-z)+1)),Z)
def positive(p):return all(x>=0 for x in p.coeffs())
def children(a,i):
 s,r=a[i:i+2];m,odd=divmod(r-s,2)
 yield a[:i]+(r,s)+a[i+2:],T
 for l in range(1,m+1 if odd else m):yield a[:i]+(r-l,s+l)+a[i+2:],T**(l+1)-T**(l-1)
 if not odd:yield a[:i]+(r-m,s+m)+a[i+2:],T**m-T**(m-1)
def vanish(a):return any(sum(a[i:])<0 for i in range(len(a)))
@cache
def straighten(a):
 if vanish(a):return ()
 i=next((i for i in range(len(a)-2,-1,-1) if a[i]<a[i+1]),None)
 if i is None:return ((a,O),)
 out={}
 for child,c in children(a,i):
  for v,p in straighten(child):out[v]=out.get(v,Z)+c*p
 return tuple((v,p) for v,p in out.items() if p)
@cache
def suffix(k,j,l,a):
 out={}
 for b in range(j+l+1):
  for c in range(l+1):
   p=P3(a,b,c)
   for v,s in straighten((k-a+b,j-b+c,l-c)):
    out[v]=out.get(v,Z)+p*s
 return {v:p for v,p in out.items() if p}
def S(k,j,l,a,C,D):
 if a<0:return Z
 return suffix(k,j,l,a).get((k+j+l-a-C-D,C,D),Z)
def run():
 print('P3 sample grid f_i<=2',flush=True)
 for a in range(3):
  for b in range(3):print(a,b,[str(P3(a,b,c)) for c in range(3)],flush=True)
 count=0
 for a,b,c in itertools.product(range(9),repeat=3):
  for i in range(3):
   f=[a,b,c];f[i]+=1
   assert positive(P3(*f)-P3(a,b,c)),(a,b,c,i)
   count+=1
 print('MONOTONIC',count,'failures=0',flush=True)
 count=0;failure=None
 for size in range(3,23):
  for beta in hl.partitions(size):
   if len(beta)!=3:continue
   k,j,l=beta
   for C in range(l+1):
    for D in range(C+1):
     for a in range(k+j+l-C-D-k):
      p=S(k,j,l,a,C,D);q=S(k,j,l,a+1,C,D)
      count+=1
      if not positive(q-p):
       failure=(beta,a,C,D,str(p),str(q),str(q-p));break
     if failure:break
    if failure:break
   if failure:break
  if failure:break
 print('SUFFIX_MONOTONE',count,'first_failure',failure,flush=True)
if __name__=='__main__':run()
