"""Unbounded Presburger certificate checker for the 3-row pawn game.
Requires Python >=3.9 and z3-solver.
Usage: python3 checker.py [candidate.json]
The exact solver, P240.txt and P320.txt are not needed.
"""
import sys,json,itertools,time,math
from collections import defaultdict
import z3 as Z
CORES=[''.join(x) for n in range(4) for x in itertools.combinations_with_replacement('1357',n)]

def OR(xs):return Z.Or(*xs)
def AND(xs):return Z.And(*xs)
def pred(x,a):
 h,p,r=a
 return x==h if p==0 else Z.And(x>=h,x%p==r)
def py_pred(x,a):
 h,p,r=a
 return x==h if p==0 else x>=h and x%p==r

def atoms(values,n,p,low=0):
 """Compress an eventually p-periodic Boolean sequence into disjoint atoms.
 Each atom is an exact value (v,0,0), or x>=h, x mod p=r.
 """
 S=set(values)
 tail={x%p for x in range(n,n+p) if x in S}
 q=next(q for q in range(1,p+1) if p%q==0 and all((r in tail)==(r%q in tail) for r in range(p)))
 residues={r%q for r in tail}
 h=max([low]+[x+1 for x in range(low,n) if (x in S)!=(x%q in residues)])
 result=[(x,0,0) for x in range(low,h) if x in S]+[(h,q,r) for r in sorted(residues)]
 assert all((x in S)==any(py_pred(x,a) for a in result) for x in range(low,n+p))
 return result

class Candidate:
 def __init__(self,path):
  self.raw=json.load(open(path))['cores'];assert set(self.raw)==set(CORES)
  self.rects={};self.diags={};self.templates={}
  b,c,d=Z.Ints('qb qc qd')
  for K in CORES:
   rects=[]
   for ks,t in self.raw[K].items():
    k=int(ks);p,nb,nd=t['p'],t['nb'],t['nd'];low=max(0,-k)
    assert p>0 and nb>=low and nd>=0
    S={tuple(x) for x in t['cells']};assert len(S)==len(t['cells'])
    assert all(low<=u<nb+p and 0<=v<nd+p for u,v in S)
    groups=defaultdict(list)
    for u in range(low,nb+p):
     ds=tuple(v for v in range(nd+p) if (u,v) in S)
     if ds:groups[ds].append(u)
    kr=[]
    for ds,bs in groups.items():
     for ba,da in itertools.product(atoms(bs,nb,p,low),atoms(ds,nd,p)):
      rects.append((k,ba,da));kr.append((ba,da))
    # Check exact equivalence on the fundamental rectangle.
    # Compression uses only divisors of p and thresholds <=nb,nd, so
    # equality here implies equality on the entire nonnegative quadrant.
    for u in range(low,nb+p):
     for v in range(nd+p):
      assert ((u,v) in S)==any(py_pred(u,ba) and py_pred(v,da) for ba,da in kr)
   self.rects[K]=rects;self.diags[K]=sorted(map(int,self.raw[K]))
   self.templates[K]=OR([Z.And(c-b==k,pred(b,ba),pred(d,da)) for k,ba,da in rects])
  self.vars=(b,c,d)
 def member(self,K,b,c,d):return Z.substitute(self.templates[K],*[(v,Z.IntVal(x) if isinstance(x,int) else x) for v,x in zip(self.vars,(b,c,d))])
 def numeric(self,K,b,c,d):return any(c-b==k and py_pred(b,ba) and py_pred(d,da) for k,ba,da in self.rects[K])
 def fixed_moves(self,K,b,c,d):
  """All column moves and all A-row moves. Repetitions are harmless."""
  ts=list(map(int,K));n=len(ts)
  def noncore(t):return (int(t==2),int(t==4),int(t==6))
  for mask in range(1,1<<n):
   co=[];db=dc=dd=0
   for i,t in enumerate(ts):
    if mask>>i&1:
     u,v,w=noncore(t&~1);db+=u;dc+=v;dd+=w
    else:co.append(t)
   yield ('A',mask),Z.BoolVal(True),''.join(map(str,co)),b+db,c+dc,d+dd
  for t,cnt in [(2,b),(4,c),(6,d)]+[(t,ts.count(t)) for t in sorted(set(ts))]:
   for s in range(t):
    if s&t!=s:continue
    co=ts.copy();db=dc=dd=0
    if t&1:co.remove(t)
    else:
     u,v,w=noncore(t);db-=u;dc-=v;dd-=w
    if s&1:co.append(s)
    else:
     u,v,w=noncore(s);db+=u;dc+=v;dd+=w
    co.sort()
    yield ('column',t,s),cnt>0,''.join(map(str,co)),b+db,c+dc,d+dd
 def row_cores(self,K,row):
  ts=list(map(int,K));indices=[i for i,t in enumerate(ts) if t&row]
  seen=set()
  for bits in itertools.product((0,1),repeat=len(indices)):
   chosen={i for i,v in zip(indices,bits) if v}
   co=''.join(map(str,sorted(t&~row if i in chosen else t for i,t in enumerate(ts))))
   key=(co,len(chosen))
   if key not in seen:seen.add(key);yield key
 def row_rect(self,row,h,k,ba,da,b,c,d):
  """Exists a row-tail move into one target rectangle, without quantifiers.
  y is the number of BC columns changed; x is deleted singleton count.
  Target b'=offset+y, d'=d-y and x+y=total.
  """
  if row==2:offset=c-k;total=k-(c-b);singles=b
  else:offset=b;total=(c-b)-k;singles=c
  # Use target b'=t. Its feasible interval is
  # max(offset,hb) <= t <= min(end,offset+d-hd).
  # The atom's b lower bound includes max(0,-k), ensuring x<=singles.
  end=offset+total;W=offset+d
  valid=total+h>0
  hb,pb,rb=ba;hd,pd,rd=da
  if pb==0:
   return Z.And(valid,hb>=offset,hb<=end,pred(W-hb,da))
  if pd==0:
   return Z.And(valid,d>=hd,W-hd<=end,pred(W-hd,ba))
  per=math.lcm(pb,pd);cases=[]
  for R in range(rb,per,pb):
   first_offset=offset+(R-offset)%per
   first_hb=hb+(R-hb)%per
   cases.append(Z.And((W-R-rd)%pd==0,
    first_offset<=end,first_offset<=W-hd,
    first_hb<=end,first_hb<=W-hd))
  return Z.And(valid,OR(cases))
 def reply(self,K,b,c,d):
  opts=[Z.And(legal,self.member(co,bb,cc,dd)) for desc,legal,co,bb,cc,dd in self.fixed_moves(K,b,c,d)]
  for row in (2,4):
   for co,h in self.row_cores(K,row):
    opts.extend(self.row_rect(row,h,k,ba,da,b,c,d) for k,ba,da in self.rects[co])
  return Z.simplify(OR(opts))


def verify(path):
 import hashlib
 from pathlib import Path
 started=time.time()
 print('Python',sys.version.split()[0],'Z3',Z.get_version_string(),flush=True)
 print('candidate SHA256',hashlib.sha256(Path(path).read_bytes()).hexdigest(),flush=True)
 C=Candidate(path)
 print('cores',len(CORES),'diagonals',sum(map(len,C.diags.values())),
       'rectangles',sum(map(len,C.rects.values())),flush=True)
 b,c,d=Z.Ints('b c d');u,v,w=Z.Ints('u v w')
 direct=trivial=linear=regions=0
 for K in CORES:
  Q=C.member(K,b,c,d);R=C.reply(K,b,c,d)
  targets={co for desc,legal,co,bb,cc,dd in C.fixed_moves(K,b,c,d)}|{K}
  for row in (2,4):targets.update(co for co,h in C.row_cores(K,row))
  period=math.lcm(*(p for co in targets for k,ba,da in C.rects[co]
                    for h,p,r in (ba,da) if p))
  kl,ku=min(C.diags[K]),max(C.diags[K])
  slices=[('below',Z.And(b>=0,c>=0,d>=0,c-b<kl),None),
          ('above',Z.And(b>=0,c>=0,d>=0,c-b>ku),None)]
  slices += [(str(k),Z.And(b>=max(0,-k),d>=0),k) for k in range(kl,ku+1)]
  for name,domain,k in slices:
   regions+=1
   # A bad state has Q=R: both true violates independence;
   # both false violates absorption.
   bad=Z.And(domain,Q==R)
   if k is not None:bad=Z.simplify(Z.substitute(bad,(c,b+k)))
   sol=Z.Solver();sol.set(timeout=200);sol.add(bad);status=sol.check()
   if status==Z.unsat:
    direct+=1;continue
   if status==Z.sat:raise RuntimeError(('counterexample',K,name,str(sol.model())))
   # A timeout is not counted as success. Exhaust every residue class,
   # leaving the quotient variables completely unbounded integers.
   dims=3 if k is None else 2
   for rs in itertools.product(range(period),repeat=dims):
    substitutions=[(b,period*u+rs[0]),(d,period*w+rs[-1])]
    if k is None:substitutions.append((c,period*v+rs[1]))
    query=Z.simplify(Z.substitute(bad,*substitutions),som=True)
    if Z.is_false(query):trivial+=1;continue
    test=Z.Solver();test.add(query);status=test.check();linear+=1
    if status!=Z.unsat:
     raise RuntimeError(('failed residue case',K,name,rs,str(status),
                         str(test.model()) if status==Z.sat else test.reason_unknown()))
   print(K or '-',name,period,'^',dims,'residue cases UNSAT',flush=True)
  print('CORE PASS',K or '-','seconds',round(time.time()-started,2),flush=True)
 target=Z.Solver();target.add(d>=0,d%2==0,Z.Not(C.member('777',0,0,d)))
 if target.check()!=Z.unsat:raise RuntimeError('target inclusion failed')
 print('TARGET PASS: every integer d>=0 even',flush=True)
 print('RESULT: all',regions,'source regions certified;',direct,'direct UNSAT;',
       trivial,'residue cases simplified to false;',linear,'residue solver UNSAT;',
       '1 target UNSAT; seconds',round(time.time()-started,2),flush=True)
 print('CERTIFICATE PASS',flush=True)

if __name__=='__main__':
 from pathlib import Path
 try:
  verify(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('candidate.json'))
 except RuntimeError as e:  # a counterexample, a failed residue case or a failed target: report it and exit 1
  print('CERTIFICATE FAIL:',e,flush=True);sys.exit(1)
