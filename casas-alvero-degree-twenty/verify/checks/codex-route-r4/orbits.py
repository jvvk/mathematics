from rur import *
from flint import *
def patterns(r=11):
 def rec(seq):
  i=len(seq)+8
  if i==r:yield seq;return
  for j in sorted({0,1,i,*seq}):
   if i==10 and j==0:continue
   yield from rec(seq+[j])
 yield from rec([])
def raw(seq):
 s=basis(19,11,7,seq)
 t=next((a for a in seq if a>1),8)
 order=','.join(['z','a']+['x%d'%k for k in [8,9,10] if k!=t]+['x%d'%t])
 return singular(s+f'ring S=19,({order}),lp;ideal B=fglm(R,I);int i;for(i=1;i<=size(B);i++){{lead(B[i]);}}short=0;B;',120)
def gen(seq,out):
 n,*lines=out.splitlines()
 if not int(n):return
 if 'B[1]' not in lines[5]:
  raise AssertionError(seq)
 p=next((a for a in seq if a>1),8)
 A=fmpz_mod_poly_ctx(19)
 def poly(l):
  par=l.split('=')[1].replace('-','+-').split('+')
  b=[0]*(int(n)+1)
  for v in par:
   if not v:continue
   fac=v.lstrip('-').split('*')
   c=(-1 if v.startswith('-') else 1)*(int(fac[0]) if fac[0].isdigit() else 1)
   e=0
   if fac[-1].startswith('x'):
    if fac[-1].split('^')[0]!='x%d'%p:continue
    e=int(fac[-1].split('^')[1]) if '^' in fac[-1] else 1
   b[e]+=c
  return A(b)
 f=poly(lines[5]);assert f.degree()==int(n)
 assert set(lines[1:5])=={'z','a',*('x%d'%i for i in (8,9,10) if i!=p)}
 coord={p:A.gen(),**{int(lines[j][1:]): -poly(lines[5+j]) for j in range(1,5) if lines[j].startswith('x')}}
 for g,e in f.factor()[1]:
  F=fq_default_ctx(modulus=g,var='u') if g.degree()>1 else fq_default_ctx(19,1,'u')
  y={7:F.one(),**{i:F([int(c) for c in (a%g).coeffs()]) for i,a in coord.items()}}
  b={11:F.one()}
  for i in [10,9,8,7]:b[i]=-sum(C(20-i,k-i)*b[k]*y[i]**(k-i) for k in b)
  P=fq_default_poly_ctx(F);z=P.gen()
  h=sum((C(20,i)//19)*b[i]*z**(i-7) for i in b)
  T=h-h(1)*z**12
  assert all(a==0 or T(a)==0 for a in y.values())
  yield F,y,T,e
