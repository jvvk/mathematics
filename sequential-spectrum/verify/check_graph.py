"""Build the whole graph G of the construction (Section 2 of the paper) for small S, with reduced constants
R and W and 2 instead of W+1 edges at each protected vertex, and check
the definition of a k-sequential labelling directly for every k in S: all vertex and edge numbers are computed and must be
k, ..., k+n-1, once each. Also: the graph is the same for every k (equal pendant counts per hub), it is connected, labellings
with one vertex number changed or two vertex numbers exchanged are rejected, and the intended labels fail for every other k <= max S + 2.
Rows are re-picked to attach vertices of Y that met no random edge (connectivity is only claimed for large N).
The exclusion of k outside S by OTHER labellings is not tested: it rests on the proof."""
import random
from collections import Counter
def build(S,N,R,reps,rng,dens=.06):
    r=len(S);n=2*N-1
    grp=lambda j:[(R**j,(4*i+4)*R**j,(4*i+3)*R**j+S[i]-S[i-1],2*R**j) for i in range(1,r)]   # traversal order A,B,D,C0
    hubs={j:sorted({R**j,2*R**j}|{v for t in grp(j) for v in t}) for j in (1,2,3)}
    def path(u,j,rev=False):
        q=[u+1-s for s in S];p=[q[0]];st=[]
        for i,(A,Bi,Di,C) in enumerate(grp(j)):
            if rev: A,Bi,Di,C=-C,-Di,-Bi,-A
            p+=[p[-1]+A,p[-1]+A+Bi,p[-1]+A+Bi-Di,p[-1]+A+Bi-Di-C]; assert p[-1]==q[i+1]
            st.append([abs(A),abs(Bi),abs(Di),abs(C)])
        return p,st
    U={v for v in path(0,1)[0]};W=max(U)-min(U)+max(S)+1
    Q=sorted({N,n}|{N+u-1 for u in U if u>0})
    if len(Q)%2:Q.append(N+W)
    a=[v for v in Q for _ in range(reps)];z=[3*N//2+6*W*i for i in range(1,len(a)+1)];assert z[-1]<n-W
    F=[abs(p-q) for p,q in zip(a,z)]
    Y=set(Q)|{v for t in z for v in range(t-W,t+1)}|{v for v in range(N,2*N) if rng.random()<dens}
    top=2*max(max(path(h,j%3+1)[0]) for j in hubs for h in hubs[j]);X0=[];Fs=sorted(F);last=top
    while last<N-10*W-1:
        last+=4*W+1+int(rng.expovariate(1/60))
        if last<N-10*W and all(abs(last-f)>4*W for f in Fs): X0.append(last)
    if len(X0)%2:X0.pop()
    P=[N-1,N-1-5*W];groups=[(hubs[j],j%3+1,False) for j in hubs]+[(X0+F,1,False),(P,1,True)]
    X=sorted(set(sum(hubs.values(),[]))|set(X0)|set(P));used=set();paths=[];need=[]
    for bs,j,rev in groups:
        assert len(bs)%2==0
        for u in bs:
            p,st=path(u,j,rev);assert not used&set(p) and len(set(p))==len(p) and 2<=min(p) and max(p)<N;used|=set(p);paths.append((p,st))
        for i,h in enumerate(st): need+=[(i,k,h[k],h[k+1]) for k in (0,2)]*(len(bs)//2)
    blocks=[];t=N//5
    for i,k,h,l in need:
        while used&{t,t+h,t+l,t+h+l}:t+=1
        used|={t,t+h,t+l,t+h+l};blocks.append((i,t,h,l))
    # fringes as in section 2: wide enough for the gaps of X at its two ends
    gap=lambda L:max(b-a for a,b in zip(L,L[1:]))
    Y|=set(range(N,N+gap(X[len(X)//2:])+2))|set(range(n-gap(X[:len(X)//2])-R-2,2*N))
    H=used|Y;rows={}
    for d in range(1,n+1):
        if d in H: continue
        for _ in range(400):
            x=rng.choice(X)
            if x+d in Y: rows[d]=x;break
        else:
            c=[x for x in X if x+d in Y];assert c,("empty row",d);rows[d]=rng.choice(c)
    assert rows[1]==N-1
    # connectivity holds w.h.p. only for large N; here re-pick rows (any pair of a row is allowed) to attach isolated y
    dy=Counter(x+d for d,x in rows.items());dx=Counter(rows.values());moved=0
    for y in sorted(Y):
        if dy[y]: continue
        for x in rng.sample(X,len(X)):
            d=y-x
            if d in rows and d!=1 and dy[rows[d]+d]>1 and dx[rows[d]]>1:
                dy[rows[d]+d]-=1;dx[rows[d]]-=1;rows[d]=x;dy[y]+=1;dx[x]+=1;moved+=1;break
    return dict(S=S,N=N,n=n,X=X,Y=Y,rows=rows,ex=list(zip(a,z)),paths=paths,blocks=blocks,hubs=hubs,U=U,moved=moved)
def leaves(G,j):                       # pendant edges (hub, lower slot) used for k = s_j
    out=[]
    for p,st in G['paths']:
        for i in range(0,len(p)-1,2):
            b=i+(i>=4*j);out.append((abs(p[b]-p[b+1]),min(p[b],p[b+1])))
    for i,t,h,l in G['blocks']:        # blocks carry steps (1,2) or (3,4); path uses 1,3 iff i<j, so 2,4 are missing iff i<j
        s,o=(l,h) if i<j else (h,l)
        out+=[(s,t),(s,t+o)]
    return out
def valid(G,k,lv,change=None):         # every edge number is computed from the numbers of its two ends
    lab={v:v if v<G['N'] else v+k-1 for v in list(G['X'])+list(G['Y'])}
    lab.update({('leaf',i):v+h+k-1 for i,(h,v) in enumerate(lv)})
    if change:change(lab)
    edges=[(x,x+d) for d,x in G['rows'].items()]+G['ex']+[(h,('leaf',i)) for i,(h,_) in enumerate(lv)]
    assert len(set(edges))==len(edges) and all(h in lab for h,_ in edges)
    al=list(lab.values())+[abs(lab[a]-lab[b]) for a,b in edges]
    return len(al)==G['n'] and sorted(al)==list(range(k,k+G['n']))
def swap(u,v):
    def f(lab):lab[u],lab[v]=lab[v],lab[u]
    return f
def connected(G):
    par={}
    def f(a):
        while par.setdefault(a,a)!=a:par[a]=par[par[a]];a=par[a]
        return a
    for d,x in G['rows'].items():par[f(x)]=f(x+d)
    for a,b in G['ex']:par[f(a)]=f(b)
    return len({f(v) for v in list(G['X'])+list(G['Y'])})==1
if not __debug__:raise SystemExit("run without -O: the checks are assertions")
rng=random.Random(23)
for S,R in [((1,2),16),((2,3),16),((1,3),16)]:
    G=build(S,300000,R,2,rng)
    cs=[]
    for j,s in enumerate(S):
        lv=leaves(G,j);cs.append(Counter(h for h,_ in lv));assert valid(G,s,lv),(S,s)
        x=rng.choice(G['X']);assert not valid(G,s,lv,lambda lab:lab.update({x:lab[x]+1}))
        for side in (G['X'],sorted(G['Y'])):                     # vertex numbers still a permutation, edges change
            assert not valid(G,s,lv,swap(*rng.sample(side,2)))
        for k in range(1,max(S)+3):
            if k!=s: assert not valid(G,k,lv)
    assert all(c==cs[0] for c in cs) and connected(G)
    D=G['rows'];low=min(min(sum(y+b in D for y in G['Y']) for b in range(-40,41) if b),
        min(sum(x-c in D for x in G['X']) for c in range(-150,151) if -c not in G['U']))
    print(S,"n",G['n'],"|X|",len(G['X']),"|Y|",len(G['Y']),"rows re-picked",G["moved"],"leaves",sum(cs[0].values()),"valid for all k in S, same graph, connected; least collisions of a wrong shift",low,flush=True)
