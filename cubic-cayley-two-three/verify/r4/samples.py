"""Independent end-to-end cycle tests in a truncated noncommutative algebra."""
from itertools import product,combinations
from verify import geometry,pick
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')


words=[''.join(t) for l in (1,2,3) for t in product('xy',repeat=l)]
ix=words.index
terms=[[(ix(w[:i]),ix(w[i:])) for i in range(1,len(w))] for w in words]
def test(p,d0=1,t=0):
    n=9 if p==3 else p
    m=n*d0
    one=(0,)*(len(words)+1)
    def mul(a,b):
        return tuple((x+y+sum(a[i]*b[j] for i,j in l))%p for x,y,l in zip(a,b,terms))+((a[-1]+b[-1])%m,)
    def gen(x,e):
        return tuple(e**len(w)%p if set(w)=={x} else 0 for w in words) if e<0 else tuple(int(x==w) for w in words)
    u,v,U,V=[gen(x,e)+((e*(1 if x=="x" else t))%m,) for e in [1,-1] for x in 'xy']
    assert mul(u,U)==mul(v,V)==one
    steps=[[one,u,v],[one,U,V]]
    def path(g,side,colors):
        for c in colors:
            g=mul(g,steps[side][c]);side^=1
        return g
    width=3 if p==3 and d0%3==0 else 1
    d=d0//width
    r,b,where=pick(p,d)
    T,o,P=geometry(n,width,r,b)
    if d>1:
        tau=(t+width//2)//width
        # For these small tests enumerate incidence trees with a marked leaf.
        def triples():
            for I in combinations(range(d),d//2):
                sets=[{i,(i+1)%d,(i+tau)%d} for i in I]
                reached={0}
                for _ in I:
                    for S in sets:
                        if S&reached:reached.update(S)
                if len(reached)!=d:continue
                for i,S in zip(I,sets):
                    leaf=(i+(1 if where=='U' else tau))%d
                    if sum(leaf in W for W in sets)==1:return I,leaf
        I,leaf=triples()
        T={(x+j*n*width,y) for x,y in T for j in range(d)}
        T.update((P[0]+j*n*width,P[1]) for j in I)
        o=o[0]+leaf*n*width,o[1]
    def vertex(i,j,side):
        k,j=divmod(j,n)
        return ((i+k*n*t)%m,j,side)
    def face(i,j):
        return [vertex(i,j,0),vertex(i,j,1),vertex(i-1,j,0),
                vertex(i-1,j+1,1),vertex(i-1,j+1,0),vertex(i,j+1,1)]
    # Cancel shared edges of the oriented face boundaries.
    def arcs(t):
        a=face(*t)
        return [(a[i],a[(i+1)%6],i%3)for i in range(6)]
    E={}
    for point in T:
        if point==o:continue
        for a,z,c in arcs(point):
            if (z,a) in E:assert E.pop((z,a))==c
            else:E[a,z]=c
    nxt={a:(z,c)for (a,z),c in E.items()}
    assert len(nxt)==len(E)==2*m*n
    center=arcs(o)
    starts=[i for i,(a,z,c) in enumerate(center) if (z,a) in E]
    i=starts[0]
    center=center[i:]+center[:i]
    side=center[0][0][2]
    arms=[]
    for i in range(0,6,2):
        a,z,c=center[i]; colors=[];q=a
        while q!=z:
            q,color=nxt[q];colors.append(color)
        assert nxt[z]==(a,c)
        arms.append(colors)
    # Quotient the derived group by the center-face increment F.
    F=path(one,side,[c for a,z,c in center])
    def quotient(g):
        assert g[-1]==0 and g[0]==g[1]==0
        k=g[ix('xy')]*pow(F[ix('xy')],-1,p)%p
        return tuple((g[i]-k*F[i])%p for i in (ix('xxy'),ix('xyy')))
    shifts=[]
    for j,A in enumerate(arms):
        tail=[c for a,z,c in center[:2*j]]
        shifts.append(quotient(path(one,side,tail+A+[center[2*j][2]]+tail[::-1])))
    def line(j,q):
        x,y=shifts[j]
        return (x*q[1]-y*q[0])%p
    # linear relation line_2 = alpha line_0 + beta line_1
    alpha,beta=next((a,b) for a,b in product(range(1,p),repeat=2)
          if all((a*line(0,q)+b*line(1,q)-line(2,q))%p==0 for q in [(1,0),(0,1)]))
    h=p//2
    S={(0,i) for i in range(h+1)}|{((-j)%p,h+j) for j in range(1,h+1)}|{(j,h)for j in range(1,h+1)}
    switches={q for q in product(range(p),repeat=2) if (alpha*line(0,q)%p,beta*line(1,q)%p) in S}
    assert len(switches)==(3*p-1)//2
    # Trace every original bipartite graph vertex, computing the switch from
    # the current group element transported back to port zero.
    seen=set();g=one;j=0;side0=side
    while (g,side) not in seen:
        back=[c for a,z,c in center[:2*j+1]][::-1]
        turn=quotient(path(g,side,arms[j]+back)) in switches
        end=center[2*j+int(turn)][2]
        for c in arms[j]+[end]:
            assert (g,side) not in seen
            seen.add((g,side))
            g=mul(g,steps[side][c]);side^=1
        j=(j+int(turn))%3
    assert (g,side,j)==(one,side0,0)
    assert len(seen)==2*m*n*p**3
    print(p,n,d0,t,shifts,len(S),len(seen))
if __name__=='__main__':
    for p in [3,5,7,11]:test(p)
    for args in [(3,3,2),(3,21,5),(3,21,17),(5,3,2),(5,7,3),(7,7,5)]:test(*args)
