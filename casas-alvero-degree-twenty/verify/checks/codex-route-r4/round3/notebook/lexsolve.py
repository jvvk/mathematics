from flint import fq_default_ctx,fq_default_poly_ctx
import re
def solve(gb):
 # polynomials parsed into coefficient and exponent tuples
 names=['x9','x10','x11','s','a']
 def parse(l):
  out=[]
  for term in l.replace('-','+-').split('+'):
   if not term:continue
   c=-1 if term[0]=='-' else 1
   ex=[0]*5
   for a in term.lstrip('-').split('*'):
    if a.isdigit():c*=int(a);continue
    x,_,e=a.partition('^')
    if x=='z':c=0;break
    ex[names.index(x)]=int(e or 1)
   if c:out.append((c,ex))
  return out
 from math import prod
 F=fq_default_ctx(19,2,'t');P=fq_default_poly_ctx(F)
 V=[F([a,b]) for a in range(19) for b in range(19)]
 def find(rows,Y):
  if len(Y)==5:yield tuple(Y[i] for i in range(5));return
  i=min(set(range(5))-set(Y),key=lambda i:min(len(set(a)-set(Y)) for a,b in rows if i in a))
  rr=[b for a,b in rows if set(a)-set(Y)=={i}]
  if rr:
   pol=P.zero()
   for b in rr:
    h=sum(c*prod(Y[j]**e for j,e in enumerate(ex) if e and j!=i)*P.gen()**ex[i] for c,ex in b)
    pol=pol.gcd(h)
   W=[v for v,e in pol.roots()] if pol else V
  else:W=V
  for t in W:yield from find(rows,{**Y,i:t})
 sols=set()
 for g in re.split('(?m)^(?=[^I\\d]|3\\*)',gb):
  if not g:continue
  head,count,*lines=g.strip().splitlines()
  if count=='0':continue
  if not count.isdigit():print(g[:50]);continue
  rr=[]
  for l in lines:
   b=parse(l.split('=')[1])
   if b:rr.append(({i for c,ex in b for i,e in enumerate(ex) if e},b))
  vs=list(find(rr,{}));print(head,count,len(vs))
  for v in vs:
   if str(v) not in sols:print(v);sols.add(str(v))
if __name__=='__main__':solve(open('lex.out').read().split('distinct')[0])
