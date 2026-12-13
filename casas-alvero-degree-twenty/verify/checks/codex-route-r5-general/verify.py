"""Verify the delivered report links, bounds and row correspondence."""
import re
from pathlib import Path
from audit import primes
for src in ['FINDINGS.md','ROUTE.md']:
    links=re.findall(r'\]\(([^) ]+)\)',Path(src).read_text())
    assert all(Path(x).is_file() for x in links)
    print(src,len(links),'file links OK')
rows=Path('degree8.out').read_text().splitlines()
checks=Path('second.out').read_text().splitlines()
assert len(rows)==len(checks)==876
for i,(line,other) in enumerate(zip(rows,checks)):
    n,w,v=line.split()
    assert other==f"{i} {w} agrees"+('' if i<854 else ' modulo three primes up to sign')
    assert int(v,16)%2==1
print('876 ordered cross-checks accounted for')
A=list(map(int,Path('bad8.txt').read_text().split()))
assert len(A)==1277 and max(A).bit_length()==4262
P=set(primes(100000))
assert set(A[:512])<=P and len(set(A[:512]))==512
assert [p for p in sorted(P) if p<1000 and p not in A[:512]]==[2,419,443,499,547,557,607,613,619,683,701,719,733,739,751,761,773,787,797,811,823,859,881,883,887,919,937,991]
print('compressed file size, largest block and small good primes OK')
for n in [12,20,24,28,30]:
    pairs=[]
    for p in sorted(P):
        if p>n: break
        if n%p: continue
        u=n
        while u%p==0: u//=p
        if u>8: assert u>p and u%p
        else: assert any(int(line.split()[-1],16)%p==0 for line in Path(f'degree{u}.out').read_text().splitlines())
        pairs.append((u,p))
    print(n,'bad (cofactor,characteristic) pairs',pairs)
