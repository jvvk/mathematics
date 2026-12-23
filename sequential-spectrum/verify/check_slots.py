"""Paths of withheld slots, reservoirs, pendant counts, windows and protected vertices (Section 2 of the paper), with R and W as in
the text, for every non-empty S in {1..6} and every k in S. The random edges are left out; no probabilistic claim is tested."""
from collections import Counter
from itertools import combinations

if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")

def test(S):
    r,T=len(S),max(S)
    R=8*(T+1)
    W=R**2
    B=W*W
    N=512*T*B
    def hubs(j):
        K=R**j
        return [(K,(4*i+4)*K,2*K,(4*i+3)*K+S[i]-S[i-1])
                for i in range(1,r)]
    H=[[a for a in sorted({a for turn in hubs(j) for a in turn}|{R**j,2*R**j})]
       for j in range(1,4)]
    positive=set()
    for i,(a,b,c,d) in enumerate(hubs(1)):
        positive.update((a+1-S[i],a+b+1-S[i],c+1-S[i+1]))
    protected={N,2*N-1}|{N+u-1 for u in positive}
    if len(protected)%2:
        protected.add(N+W)
    ends=[a for a in sorted(protected) for _ in range(W+1)]
    z=[3*N//2+6*W*i for i in range(1,len(ends)+1)]
    ex=[abs(y-a) for y,a in zip(z,ends)]
    assert max(z)<2*N-1
    assert all(b-a>4*W for a,b in zip(sorted(ex),sorted(ex)[1:]))
    ordinary=[2*B+10*W*i for i in range(20)]+ex
    rev=[N-1,N-1-5*W]
    X=set(sum(H,[])+ordinary[:20]+rev)
    groups=[(H[j],(j+1)%3+1,False) for j in range(3)]+[(ordinary,1,False),(rev,1,True)]
    assert len(set(ex))==len(ex)
    paths=[]
    slots=set()
    U=set()
    def mark(v):
        assert 1<v<N and v not in slots
        slots.add(v)
    for bases,j,back in groups:
        assert len(bases)%2==0
        for u in bases:
            q=[u+1-s for s in S]
            path=[q[0]]
            for i,(a,b,c,d) in enumerate(hubs(j)):
                if back:
                    a,b,c,d=-c,-d,-a,-b
                assert q[i]+a+b==q[i+1]+c+d
                path.extend((q[i]+a,q[i]+a+b,q[i+1]+c,q[i+1]))
            for v in path:
                mark(v)
                if bases is ordinary:
                    U.add(v-u)
            paths.append(path)
    assert min(U)==1-T and max(U)+T<=W and {u for u in U if u<=0}=={1-s for s in S}
    assert positive=={u for u in U if u>0}
    assert all(N+u-1 in protected for u in U if u>0)
    # For each segment the two possible matchings use (a,d) or (b,c).
    # In a reversed path take the same convention with the permuted lengths.
    blocks=[]
    t=N//5
    for bases,j,back in groups:
        for i,(a,b,c,d) in enumerate(hubs(j)):
            if back:
                a,b,c,d=c,d,a,b
            for h,l in [(a,b),(d,c)]:
                for _ in range(len(bases)//2):
                    while {t,t+h,t+l,t+h+l}&slots:
                        t+=1
                    for v in [t,t+h,t+l,t+h+l]:
                        mark(v)
                    blocks.append((i,h,l,t))
                    t+=1
    baseline=None
    for p,s in enumerate(S):
        used={x+1-s for x in X}|{e+1-s for e in ex}
        assert len(used)==len(X)+len(ex)
        leaves=Counter()
        def pair(v,w):
            h=abs(v-w)
            assert h in X and v not in used and w not in used
            assert (max(v,w)+s-1)-h==min(v,w)+s-1
            leaves[h]+=1
            used.update((v,w))
        for path in paths:
            assert path[4*p] in used
            for i in range(0,len(path)-1,2):
                b=i+(i>=4*p)
                pair(path[b],path[b+1])
        for i,h,l,t in blocks:
            if i<p:
                h,l=l,h
            pair(t,t+h)
            pair(t+l,t+h+l)
        assert used==slots
        if baseline is None:
            baseline=leaves
        assert leaves==baseline
    assert all(z[i]-W>z[i-1] for i in range(1,len(z)))
    assert all(0<g<=W for u in U for v in U if (g:=u-v)>0)
    return len(slots),sum(baseline.values())

for T in range(1,7):
    results=[(len(S),*test(S)) for j in range(T) for prev in combinations(range(1,T),j)
             for S in [prev+(T,)]]
    print(T,'sets',len(results),'labellings',sum(p[0] for p in results),
          'max slots',max(p[1] for p in results),'max leaves',max(p[2] for p in results))
