"""Compact bad prime table. No primality claim about unsplit cofactors."""
from math import gcd,prod
from pathlib import Path
from audit import read, primes
s=read(8)
total=prod(s.values())
small=[p for p in primes(100000) if total%p==0]
assert len(small)==512
print('trial division removed',len(small),'distinct primes')
left=[]
for v in s.values():
    for p in small:
        while v%p==0: v//=p
    if v>1: left.append(v)
# Split into pairwise coprime bases, allowing duplicate factors to be dropped.
bases=[]
while left:
    v=left.pop()
    for i,b in enumerate(bases):
        g=gcd(v,b)
        if g>1:
            bases.pop(i)
            left.extend(set(x for x in (g,v//g,b//g) if x>1))
            break
    else: bases.append(v)
bases.sort()
assert all(gcd(x,y)==1 for i,x in enumerate(bases) for y in bases[:i])
small_prod=prod(small)
large_prod=prod(bases)
allprod=small_prod*large_prod
assert total%allprod==0
# independent support equality check
for value in s.values():
    while value>1:
        g=gcd(value,allprod)
        assert g>1
        value//=g
assert gcd(small_prod,large_prod)==1
def capacity(x):
    c=0
    while x>=100001:
        c+=1
        x//=100001
    return c
print('large coprime blocks',len(bases),'largest bits',bases[-1].bit_length())
print('bad count bounds',len(small)+len(bases),len(small)+sum(map(capacity,bases)))
print('compressed product bit length',allprod.bit_length())
Path('bad8.txt').write_text(''.join(str(i)+'\n' for i in small+bases))
