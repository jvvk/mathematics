"""Positive recursion for b(t+1,t), independent of K except the final comparison.
Run: python codex_r4/positive_recursion.py [max_n=15]
"""
import sys as _s; from pathlib import Path as _P; _s.path.insert(0,str(_P(__file__).resolve().parent))  # release: explicit path for python -I
from explore import *
from collections import defaultdict
import time,signal
signal.alarm(600)
ROOT=Path(__file__).resolve().parents[1]
@cache
def gaussian(n,k):
 if k<0 or k>n or n<0:return Z
 if k==0 or k==n:return O
 return gaussian(n-1,k-1)+T**k*gaussian(n-1,k)
@cache
def Ccoef(lam,nu):
 """Coefficient at Q'_lam of C_{|lam|-|nu|} Q'_nu."""
 a=hl.conjugate(nu);b=hl.conjugate(lam);N=max(len(a),len(b));a=a+(0,)*(N+1-len(a));b=b+(0,)*(N+1-len(b));out=O
 for i in range(N):
  d=a[i]-b[i]
  if d< -1:return Z
  out*=T**(d*(d+1)//2)*gaussian(a[i]-b[i+1]+1,d+1)
 return out
@cache
def qstraighten(a):
 if vanish(a):return ()
 i=next((i for i in range(len(a)-2,-1,-1) if a[i]<a[i+1]),None)
 if i is None:return ((tuple(v for v in a if v),O),)
 s,r=a[i:i+2];m,odd=divmod(r-s,2)
 ch=[(r,s,Q)]
 ch.extend((r-e,s+e,T*(T+2)*Q**(e-1)) for e in range(1,m+1 if odd else m))
 if not odd:ch.append((r-m,s+m,T*Q**(m-1)))
 out={}
 for x,y,c in ch:
  for nu,p in qstraighten(a[:i]+(x,y)+a[i+2:]):out[nu]=out.get(nu,Z)+c*p
 return tuple((nu,p) for nu,p in out.items() if p)
DCOUNTS=defaultdict(int)
@cache
def Dg(beta):
 """sum_i prod g_i Q'_{beta-i}(q), returned in the q basis.
 g0=1, g1=0, gi=t(t+1)^(i-2) for i>=2.
 Enumerate i from right to left, pruning negative suffix sums.
 """
 out={};k=len(beta)
 def rec(j,remaining,vec,weight):
  if j<0:
   DCOUNTS['index_vectors']+=1
   for rho,p in qstraighten(vec):out[rho]=out.get(rho,Z)+weight*p
   return
  cap=beta[j]+remaining
  if cap<0:return
  rec(j-1,cap,(beta[j],)+vec,weight)
  for i in range(2,cap+1):rec(j-1,cap-i,(beta[j]-i,)+vec,weight*T*Q**(i-2))
 rec(k-1,0,(),O)
 assert all(positive(p) for p in out.values())
 return tuple(out.items())
B={():{():O}}
CCOUNTS=defaultdict(int)
@cache
def C_on_column(n,rho):
 """C_{n-|rho|} applied to an already computed positive column rho."""
 out={}
 for lam in hl.partitions(n):
  if len(lam)>len(rho)+1:continue
  p=Z
  for eta,v in B[rho].items():
   c=Ccoef(lam,eta)
   if c:p+=v*c
  if p:out[lam]=p
 CCOUNTS['column_actions']+=1
 return tuple(out.items())
def main(max_n=15):
 start=time.monotonic();columns=entries=nonzero=0;negative=mismatch=0
 by_n=[]
 for n in range(1,max_n+1):
  data=json.loads((ROOT/'compute/data'/f'n{n:02d}.json').read_text());parts=list(map(tuple,data['partitions']));idx={p:i for i,p in enumerate(parts)};nc=ne=nz=0
  for col,mu in enumerate(parts):
   out={}
   for rho,d in Dg(mu[1:]):
    for lam,c in C_on_column(n,rho):out[lam]=out.get(lam,Z)+d*c
   B[mu]=out;nc+=1
   for row,lam in enumerate(parts):
    got=out.get(lam,Z);want=hl.flint.fmpz_poly(data['b_t1_t'][row][col]);ne+=1;nz+=bool(got)
    assert positive(got),('negative',mu,lam,got)
    assert got==want,('data',mu,lam,got,want)
  columns+=nc;entries+=ne;nonzero+=nz
  rec=dict(n=n,columns=nc,entries=ne,nonzero=nz,seconds=round(time.monotonic()-start,3));by_n.append(rec)
  print('POSITIVE_RECURSION',rec,'index_vectors',DCOUNTS['index_vectors'],'C_actions',CCOUNTS['column_actions'],flush=True)
 result=dict(columns=columns,entries=entries,nonzero=nonzero,mismatches=0,negative_coefficients=0,index_vectors=DCOUNTS['index_vectors'],C_column_actions=CCOUNTS['column_actions'],qstraighten_cache=str(qstraighten.cache_info()),seconds=round(time.monotonic()-start,3),by_n=by_n)
 print('TOTAL',result,flush=True)
 if max_n==15:(ROOT/'codex_r4'/'positive_validation.json').write_text(json.dumps(result,indent=2)+'\n')
 for mu,lam in [((1,1,1,1),(2,2)),((2,2,2,2),(4,4)),((3,3,3,3),(6,6)),((2,2,2,2,2),(4,3,3)),((1,)*8,(4,4))]:
  if mu in B:print('EXAMPLE',mu,lam,str(B[mu].get(lam,Z)),flush=True)
# Release wrapper (added by the lead; mathematics unchanged): a failed assertion prints the harness marker and exits 1.
if __name__=='__main__':
 if not __debug__:sys.exit('refusing to run under python -O: the checks are assert statements')
 try:main(int(sys.argv[1]) if len(sys.argv)>1 else 15)
 except AssertionError as e:print('VALIDATION FAILED',e,flush=True);sys.exit(1)
