from itertools import permutations, combinations
from collections import defaultdict
from functools import lru_cache
import sys

def invs(n):
 a=list(range(n))
 def rec(todo):
  if not todo:
   yield tuple(a); return
  i=todo[0]
  a[i]=i
  yield from rec(todo[1:])
  for j in todo[1:]:
   a[i]=j;a[j]=i
   yield from rec([t for t in todo[1:] if t!=j])
   a[j]=j
  a[i]=i
 yield from rec(list(range(n)))

def pm(w):return tuple(tuple(int(j==v) for j in range(len(w))) for v in w)
def add(a,b,sign=1):return tuple(tuple(x+sign*y for x,y in zip(r,s)) for r,s in zip(a,b))
def asm(a):
 for rows in (a,zip(*a)):
  for r in rows:
   s=0
   for x in r:
    if x not in (-1,0,1):return False
    s+=x
    if s not in (0,1):return False
   if s!=1:return False
 return True

def syms(n):
 a=[[0]*n for _ in range(n)];col=[0]*n
 def rows(r):
  if r==n:
   if all(x==1 for x in col):yield tuple(map(tuple,a))
   return
  # Entries before diagonal were prescribed by symmetry.
  s=0
  for j in range(r):
   s+=a[r][j]
   if s not in (0,1) or col[j]+a[r][j] not in (0,1):return
  for j in range(r):col[j]+=a[r][j]
  def cells(j,h):
   if j==n:
    if h==1:yield from rows(r+1)
    return
   for x in (-1,0,1):
    if h+x not in (0,1) or col[j]+x not in (0,1):continue
    a[r][j]=x;a[j][r]=x;col[j]+=x
    yield from cells(j+1,h+x)
    col[j]-=x
   a[r][j]=a[j][r]=0
  yield from cells(r,s)
  for j in range(r):col[j]-=a[r][j]
 yield from rows(0)

def key(a,ordinary=False):
 n=len(a);south=list(range(n));w=[None]*n
 for i in range(n-1,-1,-1):
  west=None
  for j in range(n):
   x=a[i][j];s=south[j]
   if x==1:
    assert west is None and s is not None
    west=s;south[j]=None
   elif x==-1:
    assert west is not None and s is None
    south[j]=west;west=None
   elif west is not None and s is not None:
    if not ordinary:south[j],west=max(s,west),min(s,west)
   # Horizontal, vertical, and blank pass labels unchanged.
  assert west is not None
  w[i]=west
 assert all(t is None for t in south)
 return tuple(w)

def tiles(a):
 n=len(a);col=[0]*n;bl=set();up=set()
 for i in range(n):
  h=0
  for j in range(n):
   col[j]+=a[i][j]
   if i>=j:
    if h==col[j]==0:bl.add((i,j))
    if a[i][j]==-1:up.add((i,j))
   h+=a[i][j]
 return bl,up

def rothe(w):
 n=len(w);wi=[0]*n
 for i,j in enumerate(w):wi[j]=i
 return {(i,j) for i in range(n) for j in range(w[i]) if wi[j]>i}
def mute(w):
 return {(a,b) for i,j in rothe(w) for a in range(i+1) for b in range(j+1)}
def eta(z):
 q,p=max(rothe(z)); pp=z[p];qq=z[q];y=list(z)
 for i in {p,q,pp,qq}:y[i]=i
 if p!=q:
  y[p]=q;y[q]=p
  if qq!=q:y[pp]=qq;y[qq]=pp
 return tuple(y),p,q

def length(w):return sum(x>y for i,x in enumerate(w) for y in w[i+1:])
def ilen(w):return (length(w)+sum(i<x for i,x in enumerate(w)))//2

def tau(w,i,j):
 e=sorted({i,j,w[i],w[j]});arcs={tuple(sorted((r,w[r]))) for r in e if r!=w[r]};pair=(i,j);new=None
 if len(e)==2:
  a,b=e
  if not arcs:new=[(a,b)]
 elif len(e)==3:
  a,b,c=e
  if (arcs=={(a,b)} and pair in ((b,c),(a,c))) or (arcs=={(b,c)} and pair in ((a,b),(a,c))):new=[(a,c)]
 elif len(e)==4:
  a,b,c,d=e
  if arcs=={(a,b),(c,d)}:
   if pair==(b,c):new=[(a,c),(b,d)]
   elif pair in ((a,c),(b,d),(a,d)):new=[(a,d)]
  elif arcs=={(a,c),(b,d)} and pair in ((a,b),(c,d),(a,d)):new=[(a,d),(b,c)]
 if new is None:return w
 v=list(w)
 for r in e:v[r]=r
 for a,b in new:v[a]=b;v[b]=a
 return tuple(v)

@lru_cache(None)
def ranks(w):
 n=len(w);return tuple(sum(w[i]>s for i in range(r)) for r in range(n+1) for s in range(-1,n))
# Cut columns are zero-based thresholds -1,...,n-1; cut rows count entries.

def Kminus(y,p,q,world):
 cy=ranks(y);covers={tau(y,i,p) for i in range(p) if ilen(tau(y,i,p))==ilen(y)+1}
 region={k for g in covers for k,(x,t) in enumerate(zip(ranks(g),cy)) if x!=t}
 inside=list(region);outside=[k for k in range(len(cy)) if k not in region]
 return {v for v in world if all(ranks(v)[k]==cy[k] for k in outside) and all(ranks(v)[k]>=cy[k] for k in inside)}

def pivots(a,r,c):
 return [(i,j) for i in range(r+1) for j in range(c+1) if (i,j)!=(r,c) and a[i][j]==1 and all(a[t][s]==0 for t in range(i,r+1) for s in range(j,c+1) if (t,s) not in ((i,j),(r,c)))]

def inflate(a,r,c):
 ps=sorted(pivots(a,r,c));assert len(ps)>=2
 b=[list(row) for row in a];b[r][c]=0
 for i,j in ps:b[i][j]=0
 for (i,j),(k,l) in zip(ps,ps[1:]):b[i][l]=1
 b=tuple(map(tuple,b));assert asm(b)
 return b

def inflated_key(a):
 while any(-1 in row for row in a):
  r,c=next((r,c) for r,row in enumerate(a) for c,x in enumerate(row) if x==-1)
  a=inflate(a,r,c)
 return tuple(row.index(1) for row in a)

def run_asms(n):
 world=list(invs(n));groups=defaultdict(set);diff=0
 for a in syms(n):
  assert asm(a)
  w=key(a);assert w in world
  if n<=7:assert inflated_key(a)==w
  if key(a,True)!=w:diff+=1
  assert all(a[i][j]==pm(w)[i][j] for i in range(n) for j in range(n) if (i,j) not in mute(w))
  groups[w].add(a)
 total=sum(map(len,groups.values()));maps=0;upmaps=0;extra=0
 for z,aa in groups.items():
  if z==tuple(range(n)):assert len(aa)==1;continue
  y,p,q=eta(z);rr=add(pm(y),pm(z),-1);kk=Kminus(y,p,q,world)
  assert all((not rothe(v)) or max(rothe(v))<(q,p) for v in kk)
  assert all(not (mute(v)&{(i,j) for i in range(n) for j in range(n) if rr[i][j]}) for v in kk)
  images=set()
  for a in aa:
   b=add(a,rr);assert asm(b);v=key(b);assert v in kk
   assert (v==y)==(a[q][p]==0)
   ba,ua=tiles(a);bb,ub=tiles(b)
   if v==y:assert ba==bb|{(q,p)} and (q,p) not in bb and ua==ub
   else:assert ba==bb and ua==ub|{(q,p)} and (q,p) not in ub;upmaps+=1
   if ilen(v)>ilen(z):extra+=1
   images.add(b);maps+=1
  target=set().union(*(groups[v] for v in kk))
  assert images==target
  for b in target:
   a=add(b,rr,-1);assert asm(a) and key(a)==z and a in aa
 print(f'ASM N={n}: symmetric={total}, maps={maps}, upturn_maps={upmaps}, longer_targets={extra}, ordinary_vs_key={diff}, failures=0',flush=True)

def run_base(n):
 world=list(invs(n+1));zs=list(invs(n));members=0;cases=defaultdict(int);tests=0
 for short in zs:
  z=short+(n,)
  if z==tuple(range(n+1)):continue
  y,p,q=eta(z);r=add(pm(y),pm(z),-1);kk=Kminus(y,p,q,world);members+=len(kk)
  cases['A' if p==q else 'B' if z[q]==q else 'C']+=1
  for v in world:
   b=add(pm(v),r,-1);valid=asm(b)
   lhs=valid and key(b)==z
   assert lhs==(v in kk),(z,v,b,kk)
   if v in kk:assert (b[q][p]==0)==(v==y)
   tests+=1
 print(f'BASE z in I_{n}, v in I_{n+1}: z_cases={dict(cases)}, pairs={tests}, K_members={members}, failures=0',flush=True)

def active(w,h):
 return [i for i in range(h) if w[i]<w[h] and not any(w[i]<w[t]<w[h] for t in range(i+1,h))]
def H(w,h):
 n=len(w);return {r*(n+1)+(s+1) for i in active(w,h) for r in range(i+1,h+1) for s in range(w[i],w[h])}
def subsets(a):
 for mask in range(1<<len(a)):yield [a[t] for t in range(len(a)) if mask>>t&1]
def cycle(w,h,ss):
 v=list(w);carry=w[h]
 for i in ss:v[i],carry=carry,w[i]
 v[h]=carry;return tuple(v)
def twostar(n):
 ww=list(permutations(range(n)));rr={v:ranks(v) for v in ww};cases=0;members=0;maxf=0
 for y in ww:
  cy=rr[y]
  for p in range(n):
   for q in range(p+1,n):
    if y[p]<y[q]:continue
    region=H(y,p)|H(y,q);inside=list(region);out=[k for k in range(len(cy)) if k not in region]
    fibre={v for v in ww if all(rr[v][k]==cy[k] for k in out) and all(rr[v][k]>=cy[k] for k in inside)}
    gen=set()
    for I in subsets(active(y,q)):
     u=cycle(y,q,I)
     for J in subsets(active(u,p)):gen.add(cycle(u,p,J))
    assert fibre==gen,(y,p,q,fibre-gen,gen-fibre)
    for v in fibre:
     remain=(set(y[:p+1])|{y[q]})-set(v[:p+1]);assert len(remain)==1
     e=remain.pop();I=[i for i in active(y,q) if v[i]!=y[i] and (i>p or y[i]>=e)];u=cycle(y,q,I)
     J=[j for j in range(p) if v[j]!=u[j]]
     assert set(J)<=set(active(u,p)) and cycle(u,p,J)==v
    cases+=1;members+=len(fibre);maxf=max(maxf,len(fibre))
 print(f'TWOSTAR S_{n}: raw_all_permutation_cases={cases}, fibre_members={members}, max_fibre={maxf}, failures=0',flush=True)

if __name__=='__main__':
 mode=sys.argv[1]
 for n in map(int,sys.argv[2:]):
  {'asm':run_asms,'base':run_base,'star':twostar}[mode](n)
