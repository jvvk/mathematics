from check import *
from collections import Counter

def allasms(n):
 rows=[]
 def row(j,s,a):
  if j==n:
   if s==1:rows.append(tuple(a))
   return
  for x in (-1,0,1):
   if s+x in (0,1):row(j+1,s+x,a+[x])
 row(0,0,[])
 def build(a,cs):
  if len(a)==n:
   if all(s==1 for s in cs):yield tuple(a)
   return
  for r in rows:
   ns=[x+y for x,y in zip(cs,r)]
   if all(x in (0,1) for x in ns):yield from build(a+[r],ns)
 yield from build([],[0]*n)

def splice(n):
 aa=list(allasms(n));ideals=[]
 def heights(a):
  if len(a)==n:ideals.append({(i,j) for i,h in enumerate(a) for j in range(h)});return
  for h in range((a[-1] if a else n)+1):heights(a+[h])
 heights([]);count=0
 for x in aa:
  for y in aa:
   for m in ideals:
    if any(sum(x[i][j]-y[i][j] for j in range(n) if (i,j) in m) for i in range(n)):continue
    if any(sum(x[i][j]-y[i][j] for i in range(n) if (i,j) in m) for j in range(n)):continue
    z=tuple(tuple(x[i][j] if (i,j) in m else y[i][j] for j in range(n)) for i in range(n))
    assert asm(z);count+=1
 print(f'P31 N={n}: ASMs={len(aa)}, ideals={len(ideals)}, eligible_splices={count}, failures=0',flush=True)

def reduce(a,z,p,q):
 m=mute(z)-{(p,q),(q,p)};seq=[]
 while True:
  neg=[(i,j) for i,j in sorted(m) if a[i][j]==-1]
  if not neg:break
  i,j=neg[0]
  assert not any(a[r][c]==-1 for r in range(i+1) for c in range(j+1) if (r,c)!=(i,j))
  b=inflate(a,i,j)
  assert all(a[r][c]==b[r][c] for r in range(len(a)) for c in range(len(a)) if (r,c) not in m)
  seq.append((i,j));a=b
 return a,seq

def reduction(n):
 count=0;asym=0;ex=None;total=0
 for a in allasms(n):
  total+=1;z=key(a)
  if z==tuple(range(n)) or any(z[z[i]]!=i for i in range(n)):continue
  y,p,q=eta(z);r=add(pm(y),pm(z),-1);astar,seq=reduce(a,z,p,q)
  assert key(astar)==z
  pv=add(astar,r);assert asm(pv) and all(x>=0 for row in pv for x in row)
  v=key(pv);b=add(a,r);assert asm(b) and key(b)==v
  for i,j in seq:b=inflate(b,i,j)
  assert b==pv
  if a==tuple(zip(*a)) and astar!=tuple(zip(*astar)):
   asym+=1
   if ex is None:ex=(a,z,astar,v)
  count+=1
 print(f'P30/P33 N={n}: all_ASMs={total}, eligible={count}, asymmetric_reductions_of_symmetric_sources={asym}, failures=0',flush=True)
 if ex:print('asymmetric example=',ex,flush=True)

# Sparse integer multivariate polynomials: exponent 0 is beta, 1..N are x.
def plus(a,b):
 c=Counter(a);c.update(b);return {m:k for m,k in c.items() if k}
def mul(a,b):
 c=Counter()
 for m,k in a.items():
  for t,l in b.items():c[tuple(x+y for x,y in zip(m,t))]+=k*l
 return dict(c)
def term(n,beta=0,xx=()):
 m=[0]*(n+1);m[0]=beta
 for x in xx:m[x+1]+=1
 return {tuple(m):1}
def factor(n,i,j):
 if i==j:return term(n,xx=(i,))
 return plus(plus(term(n,xx=(i,)),term(n,xx=(j,))),term(n,1,(i,j)))
def dd(f,i):
 # i is zero-based variable index.
 out=Counter();j=i+2;i+=1
 for m,c in f.items():
  a,b=m[i],m[j]
  out[tuple([v+(1 if k==0 else 0) for k,v in enumerate(m)])]-=c
  if a==b:continue
  sign=1 if a>b else -1
  for k in range(abs(a-b)):
   e=list(m)
   e[i],e[j]=(a-1-k,b+k) if sign==1 else (b-1-k,a+k)
   out[tuple(e)]+=sign*c;e[0]+=1;e[i]+=1;out[tuple(e)]+=sign*c
 return {m:c for m,c in out.items() if c}

def polynomials(n):
 @lru_cache(None)
 def G(z):
  d=rothe(z)
  if d==mute(z):
   f=term(n)
   for i,j in sorted(d):
    if i>=j:f=mul(f,factor(n,i,j))
   return f
  i=next(i for i in range(n-1) if z[i]<z[i+1]);w=list(z)
  if z[i]==i and z[i+1]==i+1:w[i],w[i+1]=i+1,i
  else:
   def s(t):return i+1 if t==i else i if t==i+1 else t
   w=[s(z[s(t)]) for t in range(n)]
  assert ilen(tuple(w))==ilen(z)+1
  return dd(G(tuple(w)),i)
 bb=defaultdict(dict);count=0
 for a in syms(n):
  z=key(a);bl,up=tiles(a);power=len(bl)-ilen(z);assert power>=0
  f=term(n,power)
  for i,j in bl:f=mul(f,factor(n,i,j))
  for i,j in up:
   f=mul(f,plus(term(n),mul(term(n,1),factor(n,i,j))))
  bb[z]=plus(bb[z],f);count+=1
 for z in invs(n):assert bb[z]==G(z),(z,bb[z],G(z))
 print(f'POLYNOMIAL N={n}: symmetric_ASMs={count}, involutions={len(bb)}, exact_full_beta_x_comparisons={len(bb)}, failures=0',flush=True)

if __name__=='__main__':
 mode=sys.argv[1]
 for n in map(int,sys.argv[2:]):{'splice':splice,'reduce':reduction,'poly':polynomials}[mode](n)
