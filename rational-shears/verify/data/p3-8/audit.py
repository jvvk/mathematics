"""Standalone exact verifier. No imports from the generating programs."""
import gzip
import json
from collections import defaultdict, Counter
from fractions import Fraction
from functools import cache
from math import gcd
from pathlib import Path

if not __debug__: raise RuntimeError("Run without -O")
root = Path(__file__).parent
N = 225

def check(p,q,runs):
    # Product of q times each shear, with one factor per run.
    def word(sequence,upper):
        a,b,c,d = 1,0,0,1
        for x in sequence:
            if upper:
                b,d = q*b+p*x*a, q*d+p*x*c
                a,c = q*a,q*c
            else:
                a,c = q*a+p*x*b, q*c+p*x*d
                b,d = q*b,q*d
            upper = not upper
        return a,b,c,d
    assert len(runs) <= {3:7,4:6,5:8,6:7,7:12,8:10}[p]
    assert runs and all(type(x)==int and x>0 for x in runs)
    assert word(runs,True)==word(reversed(runs),False)

@cache
def phi(m):
    ans = m
    for d in range(2,N+1):
        if m%d==0:
            ans = ans//d*(d-1)
            while m%d==0: m//=d
    assert m==1  # all prime factors <= N
    return ans

small = set()
for line in (root/'finite.txt').read_text().splitlines():
    p,q,*xs = map(int,line.split())
    check(p,q,xs)
    small.add((p,q))
assert small == {(p,q) for p in range(3,9) for q in range(p+1,N+1) if gcd(p,q)==1}
print('finite lists',len(small))

groups = defaultdict(lambda: defaultdict(set))
counts = Counter()
evaluations = Counter()
max_degree = Counter()
with gzip.open(root/'families.jsonl.gz','rt') as f:
    for line in f:
        p,q0,M,*polys = json.loads(line)
        assert all(type(v)==int for v in (p,q0,M))
        assert 3<=p<=8 and M>0 and M%(p*p)==0
        assert N<q0<=N+M and gcd(q0,M)==1
        group = groups[p,q0%(p*p)][M]
        assert q0%M not in group
        group.add(q0%M)
        assert polys
        for v in polys:
            assert v and v[0]>0 and all(type(c)==int and c>=0 for c in v)
        degree = sum(max(1,len(v)-1) for v in polys)
        # Forward differences at zero are the coefficients in the binomial basis.
        for t in range(degree+1):
            check(p,q0+t*M,[v[0] for v in polys])
            for v in polys:
                for j in range(len(v)-1):
                    v[j] += v[j+1]
        counts[p] += 1
        evaluations[p] += degree+1
        max_degree[p] = max(max_degree[p],degree)

expected = {(p,r) for p in range(3,9) for r in range(p*p) if gcd(p,r)==1
            }
assert set(groups)==expected
for (p,r),levels in groups.items():
    mass = Fraction()
    smaller = []
    for M in sorted(levels):
        for m in smaller:
            assert M%m==0
            assert all(x%m not in levels[m] for x in levels[M])
        mass += Fraction(len(levels[M]),phi(M))
        smaller.append(M)
    assert mass == Fraction(1,phi(p*p))
print('p classes max_degree evaluations residues')
for p in range(3,9):
    print(p,counts[p],max_degree[p],evaluations[p],sum(b==p for b,_ in groups))
print('PASS')
