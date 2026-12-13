"""Independent <=4 by 4 checks for the exceptional prime list of ROUTE §9."""
from itertools import permutations
from math import prod
from pathlib import Path

def det(a):
    n=len(a)
    return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
               *prod(a[i][p[i]] for i in range(n)) for p in permutations(range(n)))

def norm(g,h):
    # ascending coefficients
    m,n=len(g)-1,len(h)-1
    return abs(det([[0]*i+g+[0]*(n-1-i) for i in range(n)]
                   +[[0]*i+h+[0]*(m-1-i) for i in range(m)]))

def factors(v):
    v=abs(v)
    assert v
    ans=set()
    i=2
    while i*i<=v:
        while v%i==0:
            ans.add(i)
            v//=i
        i+=1
    if v>1: ans.add(v)
    return ans

bad={5,7}
s=[norm([21,-6],g) for g in [[-1,-1],[7,-1],[-1,7]]]
print('multiplicity 6',s)
for r in s: bad.update(factors(r))
for B in (-1,7):
    A=21*B-7
    C=3*B-7
    D=189-80*B
    s=[abs(4*B-7),abs(14-3*B),norm([C,-B,1],[D,A])]
    print('multiplicity 5 B',B,s)
    for r in s: bad.update(factors(r))
# B=8b-1 ; A=168b-28, D=269-640b ; c=7b-1
g=[-10,25,-7]
def h(x):
    B=8*x-1
    c=B-x
    return [4*B-7,14-3*B,(21*B-7)*x-80*B+189,(21*B-7)*c-80*B+189]
H=[[-11,32],[17,-24],[269,-668,168],[297,-1004,1176]]
for x in (0,1,2):
    assert h(x)==[sum(c*x**i for i,c in enumerate(p)) for p in H]
s=[norm(g,r) for r in H]
print('multiplicity 5 B=8b-1',s)
for r in s: bad.update(factors(r))
print('union',sorted(bad))
rows=[int(l.split()[-1],16) for l in Path('degree8.out').read_text().splitlines() if l.startswith('8 000')]
assert len(rows)==14
assert set.union(*(factors(x) for x in rows))==bad
print('matches all 14 rows')
