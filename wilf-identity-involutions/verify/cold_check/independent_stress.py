from independent_histories import *
from independent_counts import y
from random import Random
from math import comb

# Force a second nontrivial wall depth in an exhaustive check.
m,n=2,5
types=Counter(); total=signed=0; images=set(); targets=set()
for h,states in all_histories(m,2*n):
    total+=1; sign=(-1)**sum(c==0 for c,x,y in h); signed+=sign
    hh,typ,data=involute(h,m,states); types[typ]+=1
    assert involute(hh,m)[0]==h
    if typ!='C': assert (-1)**sum(c==0 for c,x,y in hh)==-sign
    else:
        assert sign==1
        w=unfold(data,m); assert fold_back(w,m)==h
        key=sorted_path(w,m)
        assert w not in images and key not in targets
        images.add(w); targets.add(key)
assert total==sum(comb(2*n,r)*y(2*m,r)*y(2*m,2*n-r) for r in range(2*n+1))
assert len(images)==len(targets)==types['C']==signed==sides(2*m,n)[0]==whole_count(m,2*n)
print(f'exhaustive k=4 n=5: histories={total} A={types["A"]} B={types["B"]} fixed={types["C"]} signed={signed} whole={whole_count(m,2*n)}; PASS',flush=True)

rng=Random(20261127)
@cache
def single_moves(xs):
    out=[]
    if xs[0]==0: out.append(((0,0),xs))
    for i,x in enumerate(xs):
        for yy in (x-1,x+1):
            if yy<0 or yy in xs: continue
            zz=xs[:i]+(yy,)+xs[i+1:]
            if tuple(sorted(zz))==zz: out.append(((x,yy),zz))
    return tuple(out)
@cache
def completions(xs,left):
    start=tuple(range(len(xs)))
    if sum(xs)-sum(start)>left: return 0
    if not left: return int(xs==start)
    return sum(completions(zz,left-1) for _,zz in single_moves(xs))
def bridge(m,length,color):
    xs=tuple(range(m)); events=[]
    for left in range(length,0,-1):
        choices=[(move,zz,completions(zz,left-1)) for move,zz in single_moves(xs)]
        total=sum(w for _,_,w in choices); assert total>0
        rank=rng.randrange(total)
        for move,zz,w in choices:
            if rank<w:
                events.append((color,*move)); xs=zz; break
            rank-=w
    assert xs==tuple(range(m))
    return events
for m in range(1,5):
    types=Counter(); maxmarks=0; fixed=0
    for test in range(2000):
        N=20 if test<1000 else 40
        r=rng.randrange(N+1)
        red=iter(bridge(m,r,0)); blue=iter(bridge(m,N-r,1))
        word=[0]*r+[1]*(N-r); rng.shuffle(word)
        h=tuple(next(red if c==0 else blue) for c in word)
        hh,typ,data=involute(h,m); types[typ]+=1
        assert involute(hh,m)[0]==h
        sign=(-1)**r
        if typ!='C': assert (-1)**sum(c==0 for c,x,y in hh)==-sign
        else:
            assert sign==1
            w=unfold(data,m); assert fold_back(w,m)==h
            sorted_path(w,m); fixed+=1
            maxmarks=max(maxmarks,max((sum(data[3][ei][3] for ei in es) for root,vs,es in data[4]),default=0))
    print(f'seeded stress k={2*m}, 1000 histories each of lengths 20 and 40: A={types["A"]} B={types["B"]} fixed={fixed} max_marks_on_fixed_cycle={maxmarks}; PASS',flush=True)
print('stress failures=0; seed=20261127',flush=True)
