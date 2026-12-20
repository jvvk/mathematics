"""Checks for the tight example and the four-label cancellation in the manuscript."""
from independent import surface, subset
from itertools import combinations, permutations
from collections import Counter

def block():
    R=[[1,2,3],[0,3,2],[0,1,3],[1,0,2]]
    S=dict(zip(combinations(range(4),2),(-1,-1,-1,1,1,-1)))
    return R,S

def family(k):
    # Start bottom-to-top. Reverse the order of the bundles by adjacent swaps.
    ids=range(4*k)
    edges={i:(2*i,2*i+1) for i in ids}
    rows={i:[] for i in ids}
    signs={}
    for a in range(k):
        for b in range(a+1,k):
            for i in reversed(range(4*a,4*a+4)):
                for j in range(4*b,4*b+4):
                    rows[i].append(j)
                    rows[j].append(i)
                    signs[i,j]=-1
    R,S=block()
    for a in range(0,4*k,4):
        for i,r in enumerate(R):
            rows[a+i].extend(a+j for j in r)
        signs.update({(a+i,a+j):s for (i,j),s in S.items()})
    for i in ids:assert sorted(rows[i])==sorted(set(ids)-{i})
    return edges,rows,signs

def genus_test():
    R,S=block()
    def lengths(f):return sorted(Counter(f.values()).values())
    e,r,s=family(1)
    chi,f=surface(e,r,s)
    print('free starts',lengths(f),'chi',chi)
    assert lengths(f)==[14,18] and chi==0
    E={i:(0,i+1) for i in range(4)}
    for t in [tuple(E),*combinations(E,3)]:
        chi,f=subset(E,R,S,t)
        print('identified starts',t,lengths(f),'chi',chi)
        if len(t)==4:assert lengths(f)==[2,3,3,10,14]
        elif 0 not in t or 1 not in t:assert lengths(f)==[2,3,3,10]
        else:assert lengths(f)==[2,3,6,7]
        assert chi==(0 if len(t)==4 else 2)
    for k in range(1,9):
        e,r,s=family(k)
        assert surface(e,r,s)[0]==2-2*k
        for i in e:
            assert subset(e,r,s,set(e)-{i})[0]==4-2*k
        print('genus',k,'free arcs',4*k,'each single deletion drops genus by one')

def pairing_test():
    # Formal matchings with two ordered, oriented pairs. Rows are equations
    # obtained by expanding the two triangles based at a, swapping and negating.
    def key(a,b,c,d):
        s=1
        if a>b:a,b,s=b,a,-s
        if c>d:c,d,s=d,c,-s
        if a>c:a,b,c,d,s=c,d,a,b,-s
        return (b-1,s)
    def triangle(a,b,c):
        return ((a,b),(b,c),(c,a))
    rows=[]
    for a,b,c,d in permutations(range(4)):
        t=[0,0,0]
        for x in triangle(a,b,c):
            for y in triangle(a,b,d):
                if set(x).isdisjoint(y):
                    i,s=key(*x,*y)
                    t[i]+=s
        rows.append(t)
    def det(x,y,z):
        return sum(x[i]*(y[(i+1)%3]*z[(i+2)%3]-y[(i+2)%3]*z[(i+1)%3]) for i in range(3))
    nonzero={abs(det(*t)) for t in combinations(rows,3)}-{0}
    assert nonzero=={2}
    print('triangle equations have a 3 by 3 minor of absolute determinant 2')

if __name__=='__main__':
    assert __debug__
    pairing_test()
    genus_test()
