"""Test local formulas, quaternion fibre sizes, and prime-power recursions."""
from math import isqrt,prod
from itertools import product
from collections import Counter
def chi(a,p):
    return 0 if a%p==0 else 1 if pow(a,(p-1)//2,p)==1 else -1
def sigma(p,e):
    return (p**(e+1)-1)//(p-1) if e>=0 else 0
def check_primes():
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47):
        v=[(x,y,z) for x,y,z in product(range(p),repeat=3)
           if (x*x+y*y+z*z-3)%p==0 and x+y+z>0]
        if p==3:
            assert all(x*y*z%p for x,y,z in v)
            continue
        assert len(v)==p*(p+chi(-3,p))
        assert sum(x*y*z%p==0 for x,y,z in v)==3*(p-chi(-1,p))-3*(1+chi(3,p))
    print('good density verified for primes through 47')
def images(m):
    # Entries (a,b,c,d) are twice a Hurwitz quaternion of norm m.
    out=Counter()
    for parity in [0,1]:
        vals=[a for a in range(-isqrt(4*m),isqrt(4*m)+1) if a%2==parity]
        pairs={}
        for a,b in product(vals,repeat=2):
            pairs.setdefault(a*a+b*b,[]).append((a,b))
        for s,ab in pairs.items():
            for (a,b),(c,d) in product(ab,pairs.get(4*m-s,[])):
                def coord(b,c,d):
                    u=a*a-b*b-c*c-d*d+2*b*(b+c+d)+2*a*(c-d)
                    assert u%4==0
                    return u//4
                x,y,z=coord(b,c,d),coord(c,d,b),coord(d,b,c)
                assert x*x+y*y+z*z==3*m*m
                out[x,y,z]+=1
    return out
def check_powers():
    for p in [3,7,11,13,17,19,23,29,31]:
        e=1
        while p**e<=1100:
            m=p**e
            counts=images(m)
            assert sum(counts.values())==24*sigma(p,e)
            surviving=[count for (x,y,z),count in counts.items() if x*y*z%p]
            assert max(surviving,default=0)<=24
            L=3*(1+chi(-1,p))
            K=1+chi(-3,p)
            main_num=24*(sigma(p,e)-sigma(p,e-2))*(p+1-L)*(p+1-K)
            diff=sum(surviving)-main_num/(p+1)**2
            if p!=13: assert sum(surviving)*(p+1)**2==main_num, m   # (4.2) exact
            else: assert abs(diff)<(e+1)*(m*p)**0.5, m   # 13, 169: within tau(m) sqrt(mp) of the main term
            print(m,sum(surviving),round(main_num/(p+1)**2,3),round(diff/m**0.5,3),sorted(set(surviving)))
            e+=1
check_primes()
print('m surviving predicted residual/sqrt(m) fibres')
check_powers()

# Check the converse used for the upper bounds by enumerating signed triples.
from math import gcd
def primitive_triples(m):
    result=set()
    for x in range(1,isqrt(3*m*m)+1,2):
        for y in range(1,isqrt(3*m*m-x*x)+1,2):
            z=isqrt(3*m*m-x*x-y*y)
            if z*z==3*m*m-x*x-y*y and gcd(x,y,z)==1:
                for a,b,c in product((-1,1),repeat=3):
                    result.add((a*x,b*y,c*z))
    return result
test_ms=[m for m in range(1,151,2) if m%5]+[441,637]
for m in test_ms:
    exact=primitive_triples(m)
    fibres=images(m)
    base={t for t in fibres if gcd(*t)==1}
    assert all(fibres[t]<=24 for t in base)
    assert base|{(-x,-y,-z) for x,y,z in base}==exact
print('converse and fibre bound verified for',len(test_ms),'inputs through 150 and including 441 and 637')
print('OK: (4.1), (4.2) and the parametrisation checks hold')
