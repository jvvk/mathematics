from pathlib import Path
def part(file,start=None,end=None):
 s=Path(file+'.py').read_text()
 return s[s.index(start) if start else 0:s.index(end) if end else None].rstrip()+'\n'
def write(f,s):Path(f+'.py').write_text(s)
s=part('round2/check8',None,'S=list(labels())')
s=s.replace('Additional restriction for multiplicity 8. Requires python-flint and assertions.', 'Multiplicity 8. Python 3, python-flint, Singular, assertions enabled.')
s+=part('round2/check8','S=list(labels())').replace('remaining','Js')
s+="""
assert len(S)==15471 and stats['19']==119 and sum(stats.values())-stats['19']==72
assert len(Js)==18
V5={i:[t for c,t in S if t[:2]!=(0,0) and all(t[k-8]==c for k in J)] for i,J in enumerate(Js)}
from cert19 import middle
from cert17 import seventeen
from cert12 import twelve
done=middle(Js,V5,expansion)
done+=seventeen(Js,V5)
done+=twelve(Js,V5,expansion)
assert sorted(done)==list(range(18))
print('All 18 further sets excluded. Multiplicity eight impossible.')
"""
write('check8',s)
s=part('base',None,'Js=')+part('base','def singular','if __name__')
s+=part('hard','def Epoly','if __name__')
write('arithmetic8',s)
s=part('low11','from flint','if __name__').replace(" print('gcd',a.gcd(b))"," assert a.gcd(b)==x-1").replace(' pol=b**14*0','').replace('  for g,e in f.factor()', '  assert f!=0\n  for g,e in f.factor()')
s='from arithmetic8 import *\nfrom math import lcm\nfrom series import series\n'+s
s+=part('r11','def test','for K,u,v,w,e in pairs()').replace("if not A:print('zero',Y);return","assert A").replace('def ev(Y):return sum(c*prod(Y[i] for i in m) for m,c in B.items())','def ev(Y):\n  val=sum(c*prod(Y[i] for i in m) for m,c in B.items())\n  return val%mod if mod is not None else val').replace("if ev(Y)==0:print('higher',idx,d,{i:str(v)[:40] for i,v in Y.items()})","if ev(Y)==0:lift(Y,d)")
s+="""
def lift(Y,d):
 assert mod is None
 stats[idx,d]+=1
 new=sorted({i for m,c in D.items() if len(m)<=d+1 and c%19 for i in m if i not in Y})
 for t in product(R,repeat=len(new)):
  Z={**Y,**dict(zip(new,t))}
  if not test(Z,V):continue
  for k in range(8,19):
   if k not in J and k not in Z:
    assert min(j for j in (*J,19) if j>k)-k>d+1
  if any(series(J,Z,P,d,D)):
   assert len(Z)==11-len(J)
   print('extra order',idx,d)
   assert not any(series(J,Z,P,3,D))

def middle(Js,V5,expansion):
 global double,R,mod,P,D,V,idx,J,stats
 stats=Counter()
 done=[i for i,J0 in enumerate(Js) if min(J0) in [10,11] and i not in [10,14]]
 for r in [10,11]:
  def orbits():
   if r==11:
    yield from pairs()
    return
   def hh(z,u):return -132*u+66-55*u*z+15*z**2-(3*u+5)*z**11
   for g,e in (x*hh(x,x)).factor()[1]:
    K=fq_default_ctx(modulus=g,var='t') if g.degree()>1 else fq_default_ctx(19,1,'t')
    u=K.gen() if g.degree()>1 else K(-int(g[0]))
    yield K,u,None,K.one(),e
  def form(z,u,v,w):
   if r==11:return H(z,u,v,w)
   return -132*u+66-55*u*z+15*z**2-(3*u+5)*z**11
  degrees=[]
  for K,u,v,w,e in orbits():
   mod=None
   P=fq_default_poly_ctx(K);z=P.gen();T=form(z,u,v,w)
   assert T.degree()==11 and T(1)==0
   d=K.degree();degrees.append(d)
   fac=T.factor()[1]
   n=d*lcm(*(g.degree() for g,k in fac))
   if n>150:
    assert d==107
    mod=next(g for g,k in fac if g.degree()==8)
    assert mod.is_irreducible()
    u,v,w=P([u]),P([v]),P([w])
    R=[P.zero(),P.one(),u,v]
    a=z
    for _ in range(8):
     R.append(a)
     a=a.pow_mod(19**107,mod)
    assert all(a!=b for a,b in combinations(R,2))
    assert all(H(t,u,v)%mod==0 for t in R[1:])
    double=[]
   else:
    F=fq_default_ctx(19,n,'a');P=fq_default_poly_ctx(F)
    t=P([int(c) for c in K.modulus().coeffs()]).roots()[0][0]
    def ev(a):return sum(int(c)*t**i for i,c in enumerate(a.to_list()))
    u,w=ev(u),ev(w)
    if r==11:v=ev(v)
    T=form(P.gen(),u,v,w)
    roots=T.roots()
    R=[a for a,b in roots];double=[a for a,b in roots if b==2]
    assert len(R)+len(double)==11
    if 0 not in R:R.append(F.zero())
   for idx in done:
    J=Js[idx]
    if min(J)!=r:continue
    D=expansion(J);V=V5[idx]
    recurse({8:w,9:u} if r==10 else {8:w,9:u,10:v})
  print('r',r,'orbit degrees',sorted(degrees))
 print('middle indices',done,'series calls by index and degree',stats)
 return done
"""
write('cert19',s)
