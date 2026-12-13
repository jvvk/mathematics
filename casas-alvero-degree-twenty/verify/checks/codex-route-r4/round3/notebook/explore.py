"""Additional restriction for multiplicity 8. Requires python-flint and assertions."""
from math import comb as C, prod
from collections import Counter
from itertools import product,combinations
from flint import fq_default_ctx,fq_default_poly_ctx
assert __debug__
K=range(8,19)
def labels():
 for c in (0,1):
  for t in product(*[(1,-1) if i==10 else (0,) if i==15 else (0,1,-1) for i in K]):
   b={20:1,19:-c,15:0,10:-1}
   for k in [18,17,16,14,13,12,11,9,8]:
    b[k]=-sum(C(20-k,i-k)*b[i]*t[k-8]**(i-k) for i in range(k+1,21))%5
   s=t[2]
   if (1+3*b[16]+s*b[17]+b[18]-3*c*s-2*b[9]*s-4*b[8])%5:continue
   yield c,t
def expansion(J,m=8):
 # E summed over paths; collect monomials
 b={19:{():-1},20:{():1}}
 D=Counter()
 for k in reversed(range(m,19)):
  a=Counter()
  for j in range(k+1,21):
   for mon,c in b[j].items():
    a[mon if k in J else (k,)*(j-k)+mon]-=C(20-k,j-k)*c
  b[k]=a
  for mon,c in a.items():D[mon]+=C(20,k)//19*c
 D[()]-=1
 return D
def compatible(Y,V):
 return any(all(a!=0 or t[i-8]==0 for i,a in Y.items()) and
            all(a!=b or a==8 or t[i-8]==t[j-8] for i,a in Y.items() for j,b in Y.items()) for t in V)
def evaluate(D,Z):
 return sum(c*prod(Z[i] for i in m) for m,c in D.items())
def test(D,Y,V):
 # Merge indices only when simple equal residues force equality of witnesses.
 if not compatible(Y,V):return
 ren={i:min(j for j,b in Y.items() if a==b) for i,a in Y.items() if a!=8}
 A=Counter()
 for m,c in D.items():
  if any(Y.get(i,1)==0 for i in m):continue
  A[tuple(sorted(ren.get(i,i) for i in m))]+=c
 A={m:c%19 for m,c in A.items() if c%19}
 if not A:
  assert D[()]%361
  return
 d=min(map(len,A))
 if d>=19-r:
  print('large degree',J,d); assert False
 H={m:c for m,c in A.items() if len(m)==d}
 I=sorted({i for m in H for i in m if i not in Y})
 if I:
  choices=[R]*len(I)
  if not any(a!=0 for a in Y.values()):choices[0]=R[:2]
  for t in product(*choices):
   Z={**Y,**dict(zip(I,t))}
   if evaluate(H,Z)==0:test(D,Z,V)
  return
 if evaluate(H,Y)!=0:return
 print('higher',J,d,{i:int(z) for i,z in Y.items()},flush=True)
 assert r==9
 assert all(z==int(z) for z in Y.values())
 def corr(z):
  return (b[10]*pow(b[9],-1,19)*(15*z*z+66-81*z**11)+17*z**11*(z-1))%19
 def change(T):
  return sum(c*sum(T[i]*prod(Y[j] for j in m[:k]+m[k+1:]) for k,i in enumerate(m)) for m,c in H.items())
 double=[i for i,a in Y.items() if a==8]
 if double:
  assert corr(8)!=0
  for signs in product([1,-1],repeat=len(double)):
   if change({**dict.fromkeys(Y,0),**dict(zip(double,signs))})==0:
    print('unresolved double',J,Y);assert False
  return
 T={i:(-corr(int(z))*pow(5-17*11*int(z)**10,-1,19))%19 if z!=0 else 0 for i,z in Y.items()}
 M={m:c for m,c in A.items() if len(m)==d+1}
 I=sorted({i for m in M for i in m if i not in Y})
 assert d+1<10
 for t in product(R,repeat=len(I)):
  Z={**Y,**dict(zip(I,t))}
  if change(T)+evaluate(M,Z)==0 and compatible(Z,V):
   print('unresolved simple',J,Z);assert False
from ast import literal_eval
S=list(labels())
for l in open('rerun8.out'):
 if not l.startswith('('):continue
 J=literal_eval(l)
 V=[(c,t) for c,t in S if all(t[i-8]==c for i in J)]
 D=expansion(J)
 print(J,len(V),'L',{m[0]:c%19 for m,c in D.items() if c%19 and len(m)==1},'E',D[()]//19%19)
 for c in (0,1):
  W=[t for u,t in V if c==u]
  if W:print(c,len(W),' '.join(''.join('-0+'[i+1] for i in sorted(set(a))) for a in zip(*W)))
