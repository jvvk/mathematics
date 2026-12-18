from collections import Counter, defaultdict
from functools import cache
from independent_counts import sides

def legal_events(state):
    for color in (0,1):
        xs=state[color]
        if 0 in xs: yield (color,0,0)
        for x in sorted(xs):
            for y in (x-1,x+1):
                if y>=0 and y not in xs: yield (color,x,y)

def advance(state,event):
    color,x,y=event
    assert x in state[color]
    if x==y:
        assert x==0; return state
    assert abs(x-y)==1 and y>=0 and y not in state[color]
    new=state[color]-{x}|{y}
    return (new,state[1]) if color==0 else (state[0],new)

def states_for(h,m):
    start=frozenset(range(m)); states=[(start,start)]
    for e in h: states.append(advance(states[-1],e))
    assert states[-1]==states[0]
    return states

def all_histories(m,N):
    start=frozenset(range(m)); h=[]; states=[(start,start)]
    def rec(left):
        if left==0:
            if states[-1]==states[0]: yield tuple(h),list(states)
            return
        for e in legal_events(states[-1]):
            ns=advance(states[-1],e)
            distance=sum(abs(x-i) for xs in ns for i,x in enumerate(sorted(xs)))
            if distance>left-1: continue
            h.append(e); states.append(ns)
            yield from rec(left-1)
            states.pop(); h.pop()
    yield from rec(N)

def occupancy(states): return [Counter(xs[0])+Counter(xs[1]) for xs in states]

def graph(occ,moves):
    adj={(t,x):[] for t,c in enumerate(occ) for x,v in c.items() if v==1}
    edges=[]; doubles=[]
    def add(a,b,flip=0,mark=False):
        assert a in adj and b in adj
        idx=len(edges); edges.append((a,b,flip,mark))
        adj[a].append(idx); adj[b].append(idx)
    for t,(x,y) in enumerate(moves):
        c=occ[t]
        for z in c:
            if c[z]==1 and (x==y or z not in (x,y)):
                add((t,z),(t+1,z),mark=(x==y==z==0))
        if x==y:
            assert x==0 and c[x] in (1,2)
            if c[x]==2: doubles.append(t)
            continue
        typ=c[x],c[y]
        if typ==(1,0): add((t,x),(t+1,y))
        elif typ==(2,1): add((t,y),(t+1,x))
        elif typ==(1,1): add((t,x),(t,y),1)
        elif typ==(2,0): add((t+1,x),(t+1,y),1)
        else: raise AssertionError(typ)
    assert all(len(es)==2 for es in adj.values())
    components=[]; unseen=set(adj)
    while unseen:
        root=min(unseen); vs={root}; es=set(); todo=[root]
        while todo:
            v=todo.pop()
            for ei in adj[v]:
                es.add(ei); a,b,_,_=edges[ei]; w=b if a==v else a
                if w not in vs: vs.add(w); todo.append(w)
        unseen-=vs
        components.append((root,vs,es))
    components.sort()
    return adj,edges,components,doubles

def vertex_colors(states,adj):
    return {v:(0 if v[1] in states[v[0]][0] else 1) for v in adj}

def validate_colors(colors,edges):
    for a,b,flip,mark in edges: assert colors[a]^colors[b]==flip

def events_from_states(states,moves):
    h=[]
    for t,(x,y) in enumerate(moves):
        if x==y:
            candidates=[c for c in (0,1) if x in states[t][c]]
            assert len(candidates)==1
        else:
            candidates=[c for c in (0,1) if x in states[t][c] and y not in states[t][c] and advance(states[t],(c,x,y))==states[t+1]]
            assert len(candidates)==1,(t,x,y,states[t:t+2])
        h.append((candidates[0],x,y))
    return tuple(h)

def involute(h,m,states=None):
    if states is None: states=states_for(h,m)
    moves=[e[1:] for e in h]; occ=occupancy(states)
    adj,edges,comps,doubles=graph(occ,moves)
    colors=vertex_colors(states,adj); validate_colors(colors,edges)
    for root,vs,es in comps:
        marked={colors[edges[ei][0]] for ei in es if edges[ei][3]}
        assert len(marked)<=1  # Planar-wall lemma, checked on every input.
    if doubles:
        t=doubles[0]; c,x,y=h[t]
        return h[:t]+((1-c,x,y),)+h[t+1:],'A',None
    for root,vs,es in comps:
        if sum(edges[ei][3] for ei in es)%2:
            newstates=[]
            for t,(red,blue) in enumerate(states):
                change={x for tt,x in vs if tt==t}
                newstates.append((red^change,blue^change))
            hh=events_from_states(newstates,moves)
            assert states_for(hh,m)==newstates
            return hh,'B',None
    return h,'C',(occ,moves,adj,edges,comps,colors)

def propagate(adj,edges,comps,seeds,marks):
    values={}
    for root,vs,es in comps:
        values[root]=seeds[root]; todo=[root]
        while todo:
            v=todo.pop()
            for ei in adj[v]:
                a,b,flip,mark=edges[ei]; w=b if a==v else a
                val=values[v]^flip^(mark and marks)
                if w in values: assert values[w]==val
                else: values[w]=val; todo.append(w)
        assert all(v in values for v in vs)
    return values

def unfold(data,m):
    occ,moves,adj,edges,comps,colors=data
    side=propagate(adj,edges,comps,colors,True)
    whole=[]
    for t,c in enumerate(occ):
        z=set()
        for x,v in c.items():
            if v==2: z.update((x,-x-1))
            else: z.add(x if side[t,x]==0 else -x-1)
        assert len(z)==2*m
        whole.append(tuple(sorted(z)))
    assert whole[0]==whole[-1]==tuple(range(-m,m))
    for a,b in zip(whole,whole[1:]):
        removed=set(a)-set(b); added=set(b)-set(a)
        assert len(removed)==len(added)==1
        assert abs(next(iter(removed))-next(iter(added)))==1
    return tuple(whole)

def fold_back(whole,m):
    def fold(z): return z if z>=0 else -z-1
    occ=[Counter(fold(z) for z in zs) for zs in whole]
    moves=[]
    for a,b in zip(whole,whole[1:]):
        removed,=set(a)-set(b); added,=set(b)-set(a)
        moves.append((fold(removed),fold(added)))
    adj,edges,comps,doubles=graph(occ,moves)
    assert not doubles
    sides={v:0 if v[1] in whole[v[0]] else 1 for v in adj}
    for a,b,flip,mark in edges: assert sides[a]^sides[b]==flip^mark
    assert all(sum(edges[ei][3] for ei in es)%2==0 for _,_,es in comps)
    colors=propagate(adj,edges,comps,sides,False)
    states=[]
    for t,c in enumerate(occ):
        xs=[set(),set()]
        for x,v in c.items():
            if v==2: xs[0].add(x); xs[1].add(x)
            else: xs[colors[t,x]].add(x)
        assert len(xs[0])==len(xs[1])==m
        states.append(tuple(map(frozenset,xs)))
    h=events_from_states(states,moves)
    assert states_for(h,m)==states
    return h

@cache
def whole_count(m,N):
    start=tuple(range(-m,m)); dp={start:1}
    for t in range(N):
        nd=defaultdict(int)
        for zs,count in dp.items():
            for i,x in enumerate(zs):
                for d in (-1,1):
                    y=x+d
                    if i and y<=zs[i-1]: continue
                    if i+1<len(zs) and y>=zs[i+1]: continue
                    zz=zs[:i]+(y,)+zs[i+1:]
                    if sum(abs(a-b) for a,b in zip(zz,start))<=N-t-1: nd[zz]+=count
        dp=nd
    return dp.get(start,0)

def signature(zs,m): return tuple(zs[-1-i]-(m-1-i) for i in range(2*m))
def legal(a): return all(x>=y for x,y in zip(a,a[1:]))
def sorted_path(whole,m):
    path=[signature(zs,m) for zs in whole]; orig=tuple(path)
    word=[sum(b)-sum(a) for a,b in zip(path,path[1:])]
    A=tuple(t+1 for t,d in enumerate(word) if d==1); schedule=[]
    while any(word[t:t+2]==[-1,1] for t in range(len(word)-1)):
        t=next(t for t in range(len(word)-1) if word[t:t+2]==[-1,1])
        a,b,g=path[t:t+3]
        i=next(i for i in range(2*m) if b[i]!=a[i])
        j=next(i for i in range(2*m) if g[i]!=b[i])
        if i==j: j=next(h for h in range(2*m) if a[h]==a[i])
        bb=list(a); bb[j]+=1; path[t+1]=tuple(bb)
        assert legal(bb)
        word[t:t+2]=[1,-1]; schedule.append(t)
    n=(len(path)-1)//2
    assert word==[1]*n+[-1]*n and all(min(a)>=0 for a in path)
    # Row words are equivalent to the two SYT growth chains.
    P=tuple(next(i for i in range(2*m) if path[t+1][i]>path[t][i]) for t in range(n))
    Q=tuple(next(i for i in range(2*m) if path[-2-t][i]>path[-1-t][i]) for t in range(n))
    key=A,P,Q
    for t in reversed(schedule):
        a,b,g=path[t:t+3]
        j=next(i for i in range(2*m) if b[i]!=a[i])
        i=next(i for i in range(2*m) if g[i]!=b[i])
        if i==j: i=max(h for h in range(2*m) if a[h]==a[j])
        bb=list(a); bb[i]-=1; path[t+1]=tuple(bb)
        assert legal(bb)
    assert tuple(path)==orig
    return key

if __name__=='__main__':
    aggregate=Counter()
    for m in (1,2,3,4):
        for n in range(5):
            total=0; signed=0; types=Counter(); images=set(); targets=set()
            for h,states in all_histories(m,2*n):
                total+=1; sign=(-1)**sum(c==0 for c,x,y in h); signed+=sign
                hh,typ,data=involute(h,m,states); types[typ]+=1
                assert involute(hh,m)[0]==h
                if typ!='C': assert (-1)**sum(c==0 for c,x,y in hh)==-sign
                else:
                    assert sign==1
                    w=unfold(data,m)
                    assert fold_back(w,m)==h
                    assert w not in images; images.add(w)
                    key=sorted_path(w,m)
                    assert key not in targets; targets.add(key)
            expected=sides(2*m,n)[0]
            assert len(images)==len(targets)==types['C']==signed==expected==whole_count(m,2*n)
            aggregate.update(total=total,A=types['A'],B=types['B'],fixed=types['C'])
            print(f'k={2*m} n={n}: histories={total} A={types["A"]} B={types["B"]} fixed={types["C"]} signed={signed} whole={whole_count(m,2*n)}; PASS',flush=True)
    print(f'TOTAL {dict(aggregate)}; involution, sign, wall lemma, unfolding inverse/injectivity/surjectivity by independent whole-walk count, sorting inverse/target injectivity: failures=0',flush=True)
