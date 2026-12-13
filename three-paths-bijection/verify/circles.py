"""A direct partition of pairs of binary words for Stanley #235.
N = 1, E = 0. The maps split and join need only their single input.
"""
import sys
if not __debug__: sys.exit("refusing to run under python -O")
from collections import Counter
from itertools import combinations

def rotate(a, r):
    r %= len(a)
    return a[r:] + a[:r]

def heights(a, b):
    h = [0]
    for x, y in zip(a+a, b):
        h.append(h[-1] + int(x) - int(y))
    return h

def change(a, b, r):
    j = r % len(a)
    flip = {'1': '0', '0': '1'}
    return (a[:j] + flip[a[j]] + a[j+1:], b[:r] + flip[b[r]] + b[r+1:])

def down(a, b):
    h = heights(a, b)
    return h.index(min(h)) - 1

def starts(a, b):
    # Last minimum, then last visit to level one relative to that cut.
    h = heights(a, b)
    low = min(h)
    u = max(i for i, y in enumerate(h) if y == low)
    h = heights(rotate(a,u), rotate(b,u))
    k = max(i for i,y in enumerate(h) if y == 1)
    return u, (u+k) % len(b)

def split(pair):
    a,b = pair
    L = len(a)
    r = down(a,b)
    p,q = change(a,b,r)
    u,v = starts(p,q)
    if r < L or abs(u-v) != L:
        return p,q
    # Read the two open semicircles starting just after the second root.
    x,y = rotate(p,r),rotate(q,r)
    return r-L, x[1:], y[1:L], y[L+1:]

def join(obj):
    if len(obj)==2:
        p,q = obj
        u,v = starts(p,q)
        d = (v-u) % len(q)
        r = min(u,v) if d == len(p) else (u if d < len(p) else v)
        return change(p,q,r)
    j,x,y,z = obj
    L = len(x)+1
    r = j+L
    return rotate('0'+x,-r),rotate('1'+y+'0'+z,-r)

# Below this line only, enumerate objects and test the rule.
def words(t,n):
    for ones in combinations(range(t),n):
        yield ''.join('1' if i in ones else '0' for i in range(t))

def inspect(L,n):
    fibres = Counter()
    marked = set()
    for a in words(L,n):
        for b in words(2*L,2*n+1):
            h = heights(a,b)
            r = down(a,b)
            assert [i for i in range(2*L)
                    if min(heights(rotate(a,i+1),rotate(b,i+1))[:-1])==0]==[r]
            fibres[change(a,b,r)] += 1
            obj = split((a,b))
            assert join(obj) == (a,b)
            if len(obj)==4:
                assert obj not in marked
                marked.add(obj)
    for p in words(L,n+1):
        for q in words(2*L,2*n):
            good = [i for i in range(2*L)
                    if min(heights(rotate(p,i),rotate(q,i))[1:])>0]
            u,v = starts(p,q)
            assert sorted((u,v))==good
            assert fibres[p,q]==1+(abs(u-v)==L)
            assert split(join((p,q)))==(p,q)
    paths = list(words(L-1,n))
    count = 0
    for x in paths:
        below = [y for y in paths if min(heights(x,y))==0]
        for y in below:
            for z in below:
                count += 1
                for j in range(L):
                    obj = (j,x,y,z)
                    marked.remove(obj)
                    assert split(join(obj))==obj
    assert not marked
    sizes = Counter(fibres.values())
    print('%2d %2d %8d %8d %8d %7d' %
          (L-n-1,n,sum(fibres.values()),sizes[1],sizes[2],count))

if __name__ == '__main__':
    print(' m  n    pairs   single   double triples')
    for L in range(1,7):
        for n in range(L):
            inspect(L,n)
    for obj in [(1,'1100','1010','0011'),('11100','1010100010')]:
        a,b = join(obj)
        r = down(a,b)
        p,q = change(a,b,r)
        print('input', (a,b), 'heights', heights(a,b), 'r',r,
              'image', (p,q),'starts',starts(p,q), 'output',split((a,b)))
