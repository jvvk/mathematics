from itertools import permutations, combinations, combinations_with_replacement
from bisect import bisect_left, bisect_right
from collections import defaultdict, Counter
from math import comb

# SYT counts by adding the largest entry in every addable corner.
def tableau_levels(limit):
    levels=[{():1}]
    for size in range(limit):
        nxt=defaultdict(int)
        for shape,f in levels[-1].items():
            for i in range(len(shape)+1):
                if i==0 or (i==len(shape) or shape[i-1]>shape[i]):
                    s=list(shape)
                    if i==len(s): s.append(1)
                    else: s[i]+=1
                    nxt[tuple(s)]+=f
        levels.append(dict(nxt))
    return levels

LEVELS=tableau_levels(40)
def u(k,n): return sum(f*f for s,f in LEVELS[n].items() if len(s)<=k)
def y(k,n): return sum(f for s,f in LEVELS[n].items() if len(s)<=k)
def sides(k,n):
    return comb(2*n,n)*u(k,n),sum((-1)**r*comb(2*n,r)*y(k,r)*y(k,2*n-r) for r in range(2*n+1))

def lis(p):
    tails=[]
    for a in p:
        i=bisect_left(tails,a)
        if i==len(tails): tails.append(a)
        else: tails[i]=a
    return len(tails)

def involutions(n):
    p=[-1]*n
    def rec(rem):
        if not rem:
            yield tuple(p); return
        a,*rest=rem
        p[a]=a
        yield from rec(rest)
        for h,b in enumerate(rest):
            p[a]=b; p[b]=a
            yield from rec(rest[:h]+rest[h+1:])
        p[a]=-1
    yield from rec(list(range(n)))

def nesting_data(p):
    arcs=[(a,b) for a,b in enumerate(p) if a<b]
    def depth(arcs):
        d=[]
        for a,b in arcs:
            d.append(1+max((d[j] for j,(c,e) in enumerate(arcs[:len(d)]) if c<a<b<e),default=0))
        return max(d,default=0)
    return depth(arcs),max((depth([(a,b) for a,b in arcs if a<f<b]) for f in range(len(p)) if p[f]==f),default=0)

def insert(T,a):
    for row in T:
        i=bisect_right(row,a)
        if i<len(row): row[i],a=a,row[i]
        else: row.append(a); return
    T.append([a])

def encode(p):
    T=[]; shapes=[()]
    for j in reversed(range(len(p))):
        if p[j]<j: insert(T,p[j])
        elif p[j]>j:
            loc=[(r,row.index(j)) for r,row in enumerate(T) if j in row]
            assert len(loc)==1
            r,c=loc[0]
            assert c==len(T[r])-1 and (r+1==len(T) or len(T[r+1])<=c)
            T[r].pop()
            if not T[r]: T.pop(r)
        s=tuple(sum(len(row)>c for row in T) for c in range(max(map(len,T),default=0)))
        shapes.append(s)
    assert not T
    return tuple(shapes)

def decode(shapes):
    n=len(shapes)-1; T=[]; p=[-1]*n
    for j in range(n):
        before,after=shapes[n-j-1:n-j+1]
        # Reconstruct transpose shapes as row lengths of T.
        old=tuple(sum(x>c for x in after) for c in range(max(after,default=0)))
        new=tuple(sum(x>c for x in before) for c in range(max(before,default=0)))
        if old==new: p[j]=j; continue
        if sum(new)>sum(old):
            r=next(i for i in range(len(new)) if new[i]>(old[i] if i<len(old) else 0))
            if r==len(T): T.append([])
            T[r].append(j)
        else:
            r=next(i for i in range(len(old)) if old[i]>(new[i] if i<len(new) else 0))
            a=T[r].pop()
            if not T[r]: T.pop(r)
            for h in reversed(range(r)):
                c=bisect_left(T[h],a)-1
                assert c>=0
                T[h][c],a=a,T[h][c]
            assert a<j and p[a]==p[j]==-1
            p[a]=j; p[j]=a
    assert not T and all(a>=0 for a in p)
    return tuple(p)

if __name__=='__main__':
    checks=0
    for k in range(2,43,2):
        for n in range(21):
            assert sides(k,n)[0]==sides(k,n)[1],(k,n,sides(k,n))
            checks+=1
    print(f'W: {checks} exact checks, even k=2..42, n=0..20; failures=0',flush=True)
    for k in (2,4,6): print(f'common values k={k}, n=0..6: {[sides(k,n)[0] for n in range(7)]}',flush=True)
    print(f'odd controls (k,n,LHS,RHS): {[(k,n,*sides(k,n)) for k,n in ((1,1),(3,1),(3,2),(5,2),(5,3))]}',flush=True)
    total=0
    for n in range(9):
        hist=Counter(lis(p) for p in permutations(range(n)))
        for k in range(1,11): assert sum(v for d,v in hist.items() if d<=k)==u(k,n)
        total+=sum(hist.values())
    print(f'permutations: all {total} at sizes 0..8; LIS counts agree with u for k=1..10',flush=True)
    total=0; bound_checks=0; encoded=0
    for n in range(13):
        hist=Counter()
        for p in involutions(n):
            total+=1
            d=lis(tuple(-a for a in p)); hist[d]+=1
            nest,around=nesting_data(p)
            for m in range(1,7):
                assert (d<=2*m)==(nest<=m and around<m),(p,m,d,nest,around)
                bound_checks+=1
            if n<=10:
                shapes=encode(p)
                assert decode(shapes)==p,(p,shapes)
                for m in range(1,7):
                    valid=all(len(s)<=m for s in shapes) and all(len(shapes[n-j])<m for j,a in enumerate(p) if a==j)
                    assert valid==(d<=2*m),(p,m,shapes,d)
                encoded+=1
        for k in range(1,15): assert sum(v for d,v in hist.items() if d<=k)==y(k,n)
    print(f'involutions: all {total} at sizes 0..12; LDS counts agree with y for k=1..14',flush=True)
    print(f'Lemma 1: {bound_checks} bound checks; failures=0',flush=True)
    print(f'tableau encoding: {encoded} involutions at sizes 0..10, exact inverse and all m=1..6 bounds; failures=0',flush=True)
    # All weakly decreasing integer signatures in a finite box, including negatives.
    def legal(a): return all(x>=y for x,y in zip(a,a[1:]))
    def step(a,i,d): return a[:i]+(a[i]+d,)+a[i+1:]
    count=0
    for k in range(1,8):
        for aa in combinations_with_replacement(range(-3,4),k):
            a=aa[::-1]; du=defaultdict(set); ud=defaultdict(set)
            for i in range(k):
                b=step(a,i,-1)
                if legal(b):
                    for j in range(k):
                        g=step(b,j,1)
                        if legal(g):
                            jj=j if i!=j else next(h for h in range(k) if a[h]==a[i])
                            bb=step(a,jj,1)
                            assert legal(bb)
                            du[g].add((b,bb)); count+=1
                b=step(a,i,1)
                if legal(b):
                    for j in range(k):
                        g=step(b,j,-1)
                        if legal(g): ud[g].add(b)
            assert du.keys()==ud.keys()
            for g,pairs in du.items():
                assert len(pairs)==len({b for b,bb in pairs})==len({bb for b,bb in pairs})
                assert {bb for b,bb in pairs}==ud[g]
    print(f'local swap: {count} DU paths, k=1..7, all signatures with entries in [-3,3]; legal bijection onto UD paths; failures=0',flush=True)
