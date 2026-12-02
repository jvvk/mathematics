"""Generate or independently verify a finite coefficient-positivity certificate.

  python3 finite_proof.py generate 4 2 proof_42.json
  python3 finite_proof.py verify proof_42.json

Verification uses only Python's standard library and exact integers. Generation
uses numpy/scipy only to FIND flows; every resulting witness is checked exactly.
"""
import sys as _sys
if _sys.flags.optimize:
    print("REJECTED: refusing to run with python -O (validation uses assert)")
    _sys.exit(2)
import itertools
import json
import math
import sys
from collections import defaultdict


def cycle_type(p):
 seen=set(); sizes=[]
 for i in range(len(p)):
  if i in seen:continue
  size=0;j=i
  while j not in seen:seen.add(j);size+=1;j=p[j]
  sizes.append(size)
 return tuple(sorted(sizes,reverse=True))


def simplify(terms):
 out=defaultdict(int)
 for ns,c in terms:out[ns]+=c
 return sorted((ns,c) for ns,c in out.items() if c)


def root(a,b):
 n=a+b;terms=[]
 for p in itertools.permutations(range(n)):
  typ=cycle_type(p)
  c=a*b if typ==(a,b) else -n if typ==(n,) else 0
  if c:
   ns=tuple(sum(p[i]>=l for i in range(k,n))-max(0,n-k-l)
            for k in range(1,n) for l in range(1,n))
   assert min(ns)>=0
   terms.append((ns,c))
 return simplify(terms)


def split(terms,j,k):
 return simplify((ns[:j]+ns[j+1:],c*math.comb(ns[j],k))
                 for ns,c in terms if ns[j]>=k)


def check_flow(terms,triples):
 """A leaf proof: cancel every negative monomial using larger positive ones."""
 used=defaultdict(int);received=defaultdict(int)
 for pi,ni,mass in triples:
  assert type(pi) is int and type(ni) is int and type(mass) is int and mass>0
  assert 0<=pi<len(terms) and 0<=ni<len(terms)
  pn,pc=terms[pi];nn,nc=terms[ni]
  assert pc>0 and nc<0
  assert len(pn)==len(nn) and all(x>=y for x,y in zip(pn,nn))
  used[pi]+=mass;received[ni]+=mass
 for i,(_,c) in enumerate(terms):
  if c>0:assert used[i]<=c
  if c<0:assert received[i]==-c


def find_flow(terms):
 import numpy as np
 from scipy.sparse import csr_matrix
 from scipy.sparse.csgraph import maximum_flow
 pos=[i for i,(_,c) in enumerate(terms) if c>0]
 neg=[i for i,(_,c) in enumerate(terms) if c<0]
 if not neg:return []
 if sum(c for _,c in terms)<0:return None
 edges=[(i,j) for i,pi in enumerate(pos) for j,ni in enumerate(neg)
        if all(x>=y for x,y in zip(terms[pi][0],terms[ni][0]))]
 if len({j for _,j in edges})<len(neg):return None
 nP=len(pos);nN=len(neg);snk=nP+nN+1
 demand=-sum(terms[i][1] for i in neg)
 rows=[0]*nP+[1+i for i,j in edges]+[1+nP+j for j in range(nN)]
 cols=[1+i for i in range(nP)]+[1+nP+j for i,j in edges]+[snk]*nN
 caps=[terms[i][1] for i in pos]+[demand]*len(edges)+[-terms[j][1] for j in neg]
 # Explicit guard against the capacity range of the search library. The
 # certificate verifier itself has no fixed-width arithmetic.
 assert max(caps)<2**31
 graph=csr_matrix((np.array(caps,dtype=np.int64),(rows,cols)),shape=(snk+1,snk+1))
 result=maximum_flow(graph,0,snk)
 if int(result.flow_value)!=demand:return None
 triples=[]
 for i,j in edges:
  mass=int(result.flow[1+i,1+nP+j])
  if mass:triples.append([pos[i],neg[j],mass])
 check_flow(terms,triples)
 return triples


stats={}

def visit_count(kind):
 stats['nodes']=stats.get('nodes',0)+1
 stats[kind]=stats.get(kind,0)+1


def generate(terms,variables):
 visit_count('visited')
 if stats['nodes']>20000:raise RuntimeError('generation node limit')
 if all(c>=0 for _,c in terms):
  stats['nonnegative_leaves']=stats.get('nonnegative_leaves',0)+1
  return {'nonnegative':True}
 flow=find_flow(terms)
 if flow is not None:
  stats['flow_leaves']=stats.get('flow_leaves',0)+1
  stats['flow_triples']=stats.get('flow_triples',0)+len(flow)
  return {'flow':flow}
 assert variables and sum(c for _,c in terms)>=0,'coefficient obstruction'
 count=len(terms)
 # Deterministic exact version of a central-variable heuristic.
 scores=[]
 for j in range(len(variables)):
  vals=[ns[j] for ns,c in terms]
  scores.append((max(vals),count*sum(v*v for v in vals)-sum(vals)**2))
 j=max(range(len(variables)),key=lambda j:scores[j])
 maximum=max(ns[j] for ns,c in terms)
 children=[None]*(maximum+1)
 for k in range(maximum,-1,-1):
  children[k]=generate(split(terms,j,k),variables[:j]+variables[j+1:])
 return {'split':variables[j],'children':children}


def verify(tree,terms,variables):
 visit_count('verified')
 if set(tree)=={'nonnegative'}:
  assert tree['nonnegative'] is True and all(c>=0 for _,c in terms)
  stats['nonnegative_leaves']=stats.get('nonnegative_leaves',0)+1
 elif set(tree)=={'flow'}:
  check_flow(terms,tree['flow'])
  stats['flow_leaves']=stats.get('flow_leaves',0)+1
  stats['flow_triples']=stats.get('flow_triples',0)+len(tree['flow'])
 else:
  assert set(tree)=={'split','children'}
  j=variables.index(tree['split']);maximum=max(ns[j] for ns,c in terms)
  assert len(tree['children'])==maximum+1
  for k,child in enumerate(tree['children']):
   verify(child,split(terms,j,k),variables[:j]+variables[j+1:])


def main():
 global stats
 if sys.argv[1]=='generate':
  a,b=map(int,sys.argv[2:4]);path=sys.argv[4]
  assert a>b>=2
  terms=root(a,b);variables=list(range((a+b-1)**2))
  cert={'a':a,'b':b,'tree':generate(terms,variables)}
  generation_stats=dict(stats);stats={}
  verify(cert['tree'],terms,variables)
  with open(path,'w') as f:json.dump(cert,f,separators=(',',':'))
  print('GENERATED AND INDEPENDENTLY CHECKED',path)
  print('generation',generation_stats)
  print('verification',stats)
 elif sys.argv[1]=='verify':
  with open(sys.argv[2]) as f:cert=json.load(f)
  assert set(cert)=={'a','b','tree'}
  a,b=cert['a'],cert['b'];assert type(a) is int and type(b) is int and a>b>=2
  terms=root(a,b);variables=list(range((a+b-1)**2))
  verify(cert['tree'],terms,variables)
  print('VERIFIED: all coefficients of G_(%s,%s) are nonnegative'%(a,b))
  print(stats)
 else:raise ValueError('expected generate or verify')

if __name__=='__main__':main()
