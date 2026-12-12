"""All remaining small residuals. Exact arithmetic, coefficients packed in bytes.
(Codex, 2026-12-12; second implementation of the finite part of Proposition 7.7 for u,k>=2. Run without -O.)"""
import sys
if not __debug__: sys.exit("run without -O: this script checks with assert")
from functools import lru_cache
from math import comb
from hashlib import sha256
digest=sha256()
limit=int(sys.argv[1]) if len(sys.argv)>1 else 239
# D <= limit, L=h+k <= D/2+2.  F(1) <= 2^(D+L+1)
width=(limit+limit//2+4+7)//8
B=1<<(8*width)
Q=1+B
@lru_cache(None)
def power(i):
 return Q**i
@lru_cache(None)
def G(h,k):
 if not h or not k:return 1
 if k<h:return G(k,h)
 return G(h,k-1)+G(h-1,k)*power(k)
@lru_cache(None)
def blocks(M,a):
 if not a:return 1
 return blocks(M,a-1)*(power(M+a-1)-B)
def tri(h):return h*(h+1)//2
def check(Y,D,C,key):
 raw=Y.to_bytes((D+1)*width,'little')
 prev=0;down=False
 row=[]
 for i in range(0,len(raw),width):
  y=int.from_bytes(raw[i:i+width],'little')
  row.append(y)
  if not i:assert y==C
  assert y>0 and not (down and y>prev), key
  if y<prev:down=True
  prev=y
 assert prev==1
 digest.update((str(tuple(row))+'\n').encode())
def run():
 nc=nr=0
 for h in range(2,limit//2+1):
  for k in range(2,limit//h+1):
   L=h+k
   Y=0
   for j in range(k+1):Y=G(h,j)+(Y<<(8*width))
   check(Y,h*k,comb(L,h),(h,k,0))
   nc+=1
   D=h*k+tri(h)
   if D>limit:continue
   for M in range(2,L+1):
    m=L+1-M
    Y=0
    for v in range(max(0,h-m),min(M-1,h)+1):
     a=h-v
     Y+=power(tri(v))*G(v,M-1-v)*G(a,m-a)*blocks(M,a)
    check(Y,D,comb(L,h),(h,k,M))
    nr+=1
 print('max D',limit,'bytes per coefficient',width,'column',nc,'noncolumn',nr,'failures 0')
 print(digest.hexdigest())
 if limit==239 and digest.hexdigest()!='c88a5747aa9839bd23863d230d2d4a6c2b220e9e4eae2bd8b6909d50c78c58ef':
  print('VALIDATION FAILED: digest differs from residuals_finite.py');sys.exit(1)
run()
