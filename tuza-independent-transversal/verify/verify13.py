# Independent check via bitsets of graph vertices, columns reduced by lowest pivot.
from functools import lru_cache
n=13
full=(1<<n)-1
edges=sorted((1<<v)|(1<<((v+d)%n)) for v in range(n) for d in (1,5))
@lru_cache(None)
def matching(s):
    if not s: return (0,)
    x=s&-s
    result=list(matching(s^x))
    for i,e in enumerate(edges):
        if e&x and s&e==e:
            result.extend((1<<i)|q for q in matching(s^e))
    return tuple(result)
def bits(s):
    while s:
        yield s&-s
        s^=s&-s
def rank(vs):
    piv={}
    for x in vs:
        while x:
            b=x&-x
            if b not in piv:
                piv[b]=x
                break
            x^=piv[b]
    return len(piv)
alpha=max(x.bit_count() for x in range(full+1) if not any(x&e==e for e in edges))
print('alpha',alpha,'vertex cover',n-alpha)
M=matching(full)
for k in (3,4,5):
    B=[m for m in M if m.bit_count()==k]
    rows={m:1<<i for i,m in enumerate(B)}
    r=rank(sum(rows[m^x] for x in bits(m)) for m in M if m.bit_count()==k+1)
    print('size',k,'count',len(B),'next boundary rank',r)
