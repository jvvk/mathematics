"""Run from workspace root. Exact arithmetic. Only comparison() imports the submitted code."""
import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")
from fractions import Fraction as Q
from math import prod, factorial, comb
from functools import lru_cache
from collections import Counter
import sys

# Generate rooted unordered forests by multisets of indices, with root children
# encoded by an increasing tuple of indices. Tree i is built on forest kids[i].
kids=[]; size=[]; index={}
def forests(n, start=0):
    if n==0:
        yield ()
        return
    for i in range(start,len(kids)):
        if size[i]>n: break
        for f in forests(n-size[i],i): yield (i,)+f

def generate(n):
    for s in range(1,n+1):
        for f in forests(s-1):
            index[f]=len(kids)
            kids.append(f)
            size.append(s)

# Z evaluated at an integer base strictly larger than every coefficient.
X=1<<20
def unpack(z,b=X):
    a=[]
    shift=b.bit_length()-1
    assert b==1<<shift
    while z:
        a.append(z&(b-1))
        z>>=shift
    return a
def forest_z(f):
    return prod(tree_z(i) for i in f)

@lru_cache(None)
def tree_z(i):
    if not kids[i]: return 1
    # Descend to a parent of a leaf. Rebuild the upper component twice.
    path=[]
    while kids[i][0]!=0:
        path.append(kids[i][1:])
        i=kids[i][0]
    others=kids[i][1:]
    no_leaf=index[others]
    no_pair=None
    for siblings in path[::-1]:
        no_leaf=index[tuple(sorted(siblings+(no_leaf,)))]
        no_pair=index[siblings if no_pair is None else tuple(sorted(siblings+(no_pair,)))]
    # If the leaf edge survives, we can match it regardless of other
    # edges at its parent. Its parent has one extra neighbor if nonroot.
    return tree_z(no_leaf)+X*2**(len(others)+bool(path))*forest_z(others)*(1 if no_pair is None else tree_z(no_pair))

@lru_cache(None)
def stars(i):
    d=sum(not stars(j)[0] for j in kids[i])
    return d,tuple(sorted(([d] if d else [])+[k for j in kids[i] for k in stars(j)[1]]))

@lru_cache(None)
def params(ds):
    w=sum((Q(1,2**d) for d in ds),Q())
    u=sum((Q(1,2**d-1) for d in ds),Q())
    bounds=[]
    if len(ds)<=16:
        e=[Q(1)]
        for d in ds:
            e=[a+b/Q(2**d-1) for a,b in zip(e+[0],[0]+e)]
        for j in range(1,len(ds)+1):
            bounds.append(sum(e[l]/comb(j+l-1,l) for l in range(1,len(e))))
    return w,u,bounds

def check(z,ds,edges):
    w,u,r=params(ds)
    b=z[::-1]; s=sum(b)
    assert len(b)==len(ds)+1 and min(b)>0 and s==1<<edges
    d=Q(sum(j*c for j,c in enumerate(b)),s)
    v=Q(sum(j*j*c for j,c in enumerate(b)),s)-d*d
    assert w/2<=d<=w
    down=False
    for j,(x,y) in enumerate(zip(b,b[1:]),1):
        assert j*y<=u*(x+y) and w*x<=2*((j-1)*x+j*y)
        assert not r or y<=r[j-1]*x
        assert not (y>x and (down or (j>=2 and (d<=Q(1,2) or u<=1))))
        down |= y<x
    return d,v,w,u

def shifts(z,p):
    return (z.index(max(z))-p.index(max(p)),
            len(z)-len(p)-z[::-1].index(max(z))+p[::-1].index(max(p)))

def comparison():
    import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
    import modes
    for n in range(2,15):
        seen=set()
        for seq in modes.trees(n):
            stack=[]
            for h in seq+[-1]:
                while len(stack)>h and stack:
                    node=index[tuple(sorted(stack.pop()))]
                    if stack: stack[-1].append(node)
                stack.append([])
            assert size[node]==n and node not in seen
            seen.add(node)
            a,b=modes.build(seq)
            assert unpack(tree_z(node))==modes.Z((a,b))
            assert unpack((1<<len(kids[node]))*forest_z(kids[node]))==modes.padd(a,b[1:])
        assert len(seen)==size.count(n)
    print('Generator, Z and scaled deletion vs submission through 14: MATCH')

def regular(br,r):
    edges=0
    for k in br[::-1]: edges=k*(1+edges)
    base=1<<(r*edges+1)
    z=del_z=1; gain=0; ds=[]; center=False
    for k in br[::-1]:
        total=(2*z)**k
        # Every connecting edge can be absent. A retained one increases
        # rank exactly when the child can be left free.
        no_gain=(z+gain)**k
        gain=(total-no_gain)<<(r*edges+1)
        z,del_z=no_gain+gain,total
        ds=ds*k+([] if center else [k])
        center=not center
    return unpack(z**r,base),unpack(del_z,base),tuple(sorted(ds*r)),r*edges

def big():
    for n in (13,15,17):
        z,p,_,_=regular([n,1],1)
        # Closed form by counting retained bottom edges.
        assert p==[comb(n,k)*2**n for k in range(n+1)]
        assert z==[comb(n,k)*2**k+(comb(n,k-1)*(2**n-2**(k-1)) if k else 0) for k in range(n+1)]
        print(n,shifts(z,p))
        if n==15: print(p[7:9],z[7:11])
    for br,r in [([1]*160,1),([3]*5,1),([5,200,1],1),([49,17],1),
                 ([49,17],8),([32,6,4],1),([8,8,8],1),([10],500)]:
        z,p,ds,e=regular(br,r)
        d,v,w,u=check(z,ds,e)
        b=z[::-1]
        bad=[i for i in range(1,len(b)-1) if b[i]**2<=b[i-1]*b[i+1]]
        print(br if len(br)<10 else 'path(160 edges)',r,len(z)-1,w,
              round(float(d),6),round(float(v),6),min(bad,key=lambda j:abs(d-j),default='-'))

if __name__=='__main__':
    assert __debug__
    for a,b,c in [(Q(5,3),2,2),(Q(10,9),1,1)]:
        terms=[c*a**i/factorial(i+b) for i in range(1,6)]
        s=sum(terms[:4])+Q(4,3)*terms[4]
        print('Series upper bound',s)
        assert s<1
    generate(15)
    lo=hi=None
    for n in range(2,16):
        changes=set()
        for i in range(len(size)):
            if size[i]!=n: continue
            z=unpack(tree_z(i))
            p=unpack((1<<len(kids[i]))*forest_z(kids[i]))
            changes.add(shifts(z,p))
            d,v,w,u=check(z,stars(i)[1],n-1)
            if lo is None or v/w<lo: lo=v/w
            if hi is None or v/w>hi: hi=v/w
        print(n,size.count(n),sorted(changes))
        if n==14: print('Through 14',sum(2<=s<=14 for s in size),lo,hi)
    comparison()
    big()
    count=Counter()
    for n in range(15):
        for f in forests(n):
            ds=tuple(sorted(k for j in f for k in stars(j)[1]))
            d,v,w,u=check(unpack(forest_z(f)),ds,n-len(f))
            count['all']+=1
            count['empty edge set']+=int(not ds)
            count['D=1/2']+=int(2*d==1)
            count['U=1']+=int(u==1)
            count['D<=1/2<U/2']+=int(2*d<=1<u)
            count['U<=1<2D']+=int(u<=1<2*d)
            count['intermediate']+=int(u>1 and 2*d>1)
    print('Rooted forests through 14',dict(count))
