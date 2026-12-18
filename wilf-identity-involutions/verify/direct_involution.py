"""A direct color-component involution for Wilf's even-height identity.

Coordinates of a folded walker are nonnegative integers; the edge 0 -> -1
is a loop at 0. Red is 0, blue is 1. Time runs in decreasing label order.
No enumeration/ranking matching of the positive and negative sets is used.
"""
from collections import defaultdict
from itertools import combinations
from math import comb
import argparse
import time


def moves(pos):
    for x in pos:
        for d in (-1, 1):
            y = x + d
            if y == -1:
                yield x, x, pos
            elif y not in pos:
                yield x, y, tuple(sorted((set(pos) - {x}) | {y}))


def histories(m, length):
    start = tuple(range(m))
    def rec(a, b, steps):
        left = length - len(steps)
        # Each color must return to its own starting configuration.
        if sum(abs(x-y) for p in (a,b) for x,y in zip(p,start)) > left:
            return
        if left == 0:
            if a == b == start:
                yield tuple(steps)
            return
        for color,p in enumerate((a,b)):
            for x,y,q in moves(p):
                steps.append((color,x,y))
                yield from rec(q,b,steps) if color == 0 else rec(a,q,steps)
                steps.pop()
    yield from rec(start,start,[])


def configurations(h, m):
    a,b = set(range(m)),set(range(m))
    states = [(frozenset(a),frozenset(b))]
    for color,x,y in h:
        p = (a,b)[color]
        assert x in p and (x == y == 0 or y not in p)
        p.remove(x); p.add(y)
        states.append((frozenset(a),frozenset(b)))
    return states


def skeleton(h, m):
    states = configurations(h,m)
    singles = [a ^ b for a,b in states]
    adj = defaultdict(list)
    edges = []
    double_loops = []
    def edge(u,v,flip,mark=False):
        eid = len(edges)
        edges.append((u,v,flip,mark))
        adj[u].append((v,flip,mark,eid))
        adj[v].append((u,flip,mark,eid))
    for t,(_,x,y) in enumerate(h):
        a,b = states[t]
        if x == y:
            if x in a & b:
                double_loops.append(t)
            for z in singles[t]:
                edge((t,z),(t+1,z),False,z == 0)
            continue
        for z in singles[t] - {x,y}:
            edge((t,z),(t+1,z),False)
        cx = int(x in a) + int(x in b)
        cy = int(y in a) + int(y in b)
        if (cx,cy) == (1,0):
            edge((t,x),(t+1,y),False)
        elif (cx,cy) == (2,1):
            edge((t,y),(t+1,x),False)
        elif (cx,cy) == (1,1):
            edge((t,x),(t,y),True)
        elif (cx,cy) == (2,0):
            edge((t+1,x),(t+1,y),True)
        else:
            raise AssertionError((cx,cy))
    components = []
    seen = set()
    for root in sorted(adj):
        if root in seen: continue
        verts, eids, stack = set(),set(),[root]
        while stack:
            u = stack.pop()
            if u in verts: continue
            verts.add(u)
            assert len(adj[u]) == 2
            for v,_,_,eid in adj[u]:
                eids.add(eid)
                stack.append(v)
        seen.update(verts)
        marks = [eid for eid in sorted(eids) if edges[eid][3]]
        components.append((root,verts,marks))
    return states,adj,edges,components,double_loops


def vertex_color(v,states):
    t,x = v
    assert x in states[t][0] ^ states[t][1]
    return 0 if x in states[t][0] else 1


def read_steps(states, old):
    h = []
    for t,(_,x,y) in enumerate(old):
        if x == y:
            a,b = states[t]
            assert x in a ^ b
            color = 0 if x in a else 1
        else:
            changed = [c for c in (0,1) if states[t][c] != states[t+1][c]]
            assert len(changed) == 1
            color = changed[0]
            assert states[t][color] - states[t+1][color] == {x}
            assert states[t+1][color] - states[t][color] == {y}
        h.append((color,x,y))
    return tuple(h)


def involution(h,m, data=None):
    states,adj,edges,components,double_loops = data or skeleton(h,m)
    if double_loops:
        t = double_loops[0]
        ans = list(h)
        color,x,y = ans[t]
        ans[t] = (1-color,x,y)
        return tuple(ans)
    odd = [comp for comp in components if len(comp[2]) % 2]
    if not odd: return h
    # All choices depend only on the uncolored skeleton.
    # Rule B as in the paper and in Lean: the odd component carrying the earliest mark.
    root,verts,marks = min(odd,key=lambda comp: min(edges[eid][0][0] for eid in comp[2]))
    switched = [[set(a),set(b)] for a,b in states]
    for t,x in verts:
        c = vertex_color((t,x),states)
        switched[t][c].remove(x)
        switched[t][1-c].add(x)
    assert all(len(a) == len(b) == m for a,b in switched)
    return read_steps(switched,h)


def unfold(h,m,data=None):
    states,adj,edges,components,double_loops = data or skeleton(h,m)
    assert not double_loops
    sides = {}
    for root,verts,marks in components:
        assert len(marks) % 2 == 0
        # This is the planar-wall lemma, also tested separately here.
        mark_colors = {vertex_color(edges[eid][0],states) for eid in marks}
        assert len(mark_colors) <= 1
        sides[root] = vertex_color(root,states)
        stack = [root]
        while stack:
            u = stack.pop()
            for v,flip,mark,_ in adj[u]:
                sv = sides[u] ^ flip ^ mark
                if v in sides:
                    assert sides[v] == sv
                else:
                    sides[v] = sv; stack.append(v)
    full = []
    for t,(a,b) in enumerate(states):
        pos = set()
        for x in a & b:
            pos.update((x,-x-1))
        for x in a ^ b:
            pos.add(x if sides[(t,x)] == 0 else -x-1)
        assert len(pos) == 2*m
        full.append(tuple(sorted(pos)))
    for p,q in zip(full,full[1:]):
        differences = [y-x for x,y in zip(p,q)]
        assert sum(abs(d) for d in differences) == 1
    return tuple(full)


def refold(full):
    """Inverse of unfold, including recovery of a positive fixed history."""
    m = len(full[0]) // 2
    shape_states = []
    fake_states = []
    raw = []
    for p in full:
        pos = {x for x in p if x >= 0}
        neg = {-x-1 for x in p if x < 0}
        shape_states.append((pos,neg))
    # Build the same uncolored graph directly from the full walk. Actual sides
    # are opposite across cups/caps and flip at wall marks. Recover original
    # colors using the anchor side and the ordinary (unmarked) edge constraints.
    singles = [a ^ b for a,b in shape_states]
    adj = defaultdict(list)
    def edge(u,v,flip,mark=False):
        adj[u].append((v,flip,mark)); adj[v].append((u,flip,mark))
    for t,(p,q) in enumerate(zip(full,full[1:])):
        xfull = next(iter(set(p)-set(q)))
        yfull = next(iter(set(q)-set(p)))
        x = xfull if xfull >= 0 else -xfull-1
        y = yfull if yfull >= 0 else -yfull-1
        raw.append((0,x,y))
        if x == y:
            for z in singles[t]: edge((t,z),(t+1,z),False,z == 0)
            continue
        for z in singles[t]-{x,y}: edge((t,z),(t+1,z),False)
        a,b = shape_states[t]
        cx,cy = int(x in a)+int(x in b),int(y in a)+int(y in b)
        if (cx,cy) == (1,0): edge((t,x),(t+1,y),False)
        elif (cx,cy) == (2,1): edge((t,y),(t+1,x),False)
        elif (cx,cy) == (1,1): edge((t,x),(t,y),True)
        elif (cx,cy) == (2,0): edge((t+1,x),(t+1,y),True)
        else: raise AssertionError((cx,cy))
    colors = {}
    for root in sorted(adj):
        if root in colors: continue
        t,x = root
        colors[root] = 0 if x in shape_states[t][0] else 1
        stack = [root]
        while stack:
            u = stack.pop()
            for v,flip,_ in adj[u]:
                c = colors[u] ^ flip
                if v in colors: assert colors[v] == c
                else: colors[v] = c; stack.append(v)
    for t,(a,b) in enumerate(shape_states):
        red,blue = set(a & b),set(a & b)
        for x in a ^ b:
            (red,blue)[colors[(t,x)]].add(x)
        assert len(red) == len(blue) == m
        fake_states.append((red,blue))
    return read_steps(fake_states,raw)


def full_to_target(full):
    """Sort D,U pairs by a reversible local diamond rule on signatures."""
    k = len(full[0]); length = len(full)-1
    # Descending weak signatures, with zero initial signature.
    path = [tuple(p[k-1-i] - full[0][k-1-i] for i in range(k)) for p in full]
    signs = [sum(b)-sum(a) for a,b in zip(path,path[1:])]
    subset = tuple(i+1 for i,s in enumerate(signs) if s == 1)
    word = list(signs)
    swaps = []
    # Fixed bubble-sort schedule determined solely by the original +/- word.
    while True:
        j = next((j for j in range(length-1) if word[j:j+2] == [-1,1]),None)
        if j is None: break
        a,b,c = path[j:j+3]
        if a == c:
            i = next(i for i in range(k) if b[i] != a[i])
            # Lemma 7: removal from row i <-> addition to row i+1, cyclically.
            z = (i + 1) % k
            mid = list(a); mid[z] += 1
        else:
            mid = [a[i]+c[i]-b[i] for i in range(k)]
        path[j+1] = tuple(mid)
        assert all(mid[i] >= mid[i+1] for i in range(k-1))
        word[j:j+2] = [1,-1]; swaps.append(j)
    n = length//2
    assert word == [1]*n+[-1]*n
    P = tuple(next(i for i in range(k) if path[j+1][i] > path[j][i]) for j in range(n))
    Q = tuple(next(i for i in range(k) if path[length-j-1][i] > path[length-j][i]) for j in range(n))
    return subset,P,Q


def target_to_full(target,k):
    subset,P,Q = target
    n = len(P); length=2*n
    word = [1 if i+1 in subset else -1 for i in range(length)]
    swaps=[]
    while True:
        j = next((j for j in range(length-1) if word[j:j+2] == [-1,1]),None)
        if j is None: break
        word[j:j+2]=[1,-1]; swaps.append(j)
    path=[(0,)*k]; a=[0]*k
    for i in P:
        a[i]+=1; path.append(tuple(a))
    for i in reversed(Q):
        a[i]-=1; path.append(tuple(a))
    assert a == [0]*k
    for j in reversed(swaps):
        a,b,c=path[j:j+3]
        if a == c:
            i=next(i for i in range(k) if b[i]!=a[i])
            z=(i-1)%k  # inverse of Lemma 7: addition to row i <-> removal from row i-1, cyclically
            mid=list(a); mid[z]-=1
        else: mid=[a[i]+c[i]-b[i] for i in range(k)]
        path[j+1]=tuple(mid)
    m=k//2
    return tuple(tuple(a[k-1-i]+i-m for i in range(k)) for a in path)


def row_insert(T,x):
    T=[list(row) for row in T]
    for row in T:
        j=next((j for j,v in enumerate(row) if v>x),len(row))
        if j==len(row): row.append(x); return T
        row[j],x=x,row[j]
    T.append([x]); return T


def reverse_insert(T,row):
    T=[list(r) for r in T]
    x=T[row].pop()
    if not T[row]: T.pop(row)
    for i in range(row-1,-1,-1):
        j=max(j for j,v in enumerate(T[i]) if v<x)
        T[i][j],x=x,T[i][j]
    return T,x


def transpose(shape):
    return tuple(sum(x>j for x in shape) for j in range(max(shape,default=0)))


def matching_to_folded(inv,m):
    T=[]; pos=tuple(range(m)); h=[]
    for j in sorted(inv,reverse=True):
        if inv[j]<j: T=row_insert(T,inv[j])
        elif inv[j]>j:
            row=next(i for i,r in enumerate(T) if r[-1]==j)
            T[row].pop()
            if not T[row]: T.pop(row)
        shape=transpose(tuple(map(len,T)))
        assert len(shape)<=m
        new=tuple(i+(shape[m-1-i] if m-1-i<len(shape) else 0) for i in range(m))
        if new==pos:
            assert inv[j]==j and pos[0]==0
            h.append((0,0))
        else:
            x=next(iter(set(pos)-set(new))); y=next(iter(set(new)-set(pos)))
            h.append((x,y))
        pos=new
    assert pos==tuple(range(m))
    return tuple(h)


def folded_to_matching(h,labels,m):
    pos=tuple(range(m)); shapes=[()]
    for x,y in h:
        assert x in pos
        if x!=y: pos=tuple(sorted((set(pos)-{x})|{y}))
        lam=tuple(pos[m-1-i]-(m-1-i) for i in range(m))
        shapes.append(transpose(lam))
    T=[]; inv={}
    for t in range(len(h)-1,-1,-1):
        j=labels[t]
        before,after=shapes[t],shapes[t+1]
        if sum(after)>sum(before):
            row=next(i for i in range(len(after)) if after[i]>(before[i] if i<len(before) else 0))
            T,a=reverse_insert(T,row)
            inv[a]=j; inv[j]=a
        elif sum(after)<sum(before):
            row=next(i for i in range(len(before)) if before[i]>(after[i] if i<len(after) else 0))
            while len(T)<=row: T.append([])
            T[row].append(j)
        else: inv[j]=j
    assert not T
    return inv


def history_to_pair(h,m):
    N=len(h); pair=[]
    for c in (0,1):
        hc=[(x,y) for cc,x,y in h if cc==c]
        labels=[N-t for t,(cc,x,y) in enumerate(h) if cc==c]
        pair.append(folded_to_matching(hc,labels,m))
    return tuple(pair)


def pair_to_history(pair,m):
    N=sum(map(len,pair)); events={}
    for c,inv in enumerate(pair):
        hc=matching_to_folded(inv,m)
        for j,(x,y) in zip(sorted(inv,reverse=True),hc): events[j]=(c,x,y)
    return tuple(events[j] for j in range(N,0,-1))


def lds(inv):
    from bisect import bisect_left
    tails=[]
    for j in sorted(inv):
        x=-inv[j]; i=bisect_left(tails,x)
        if i==len(tails): tails.append(x)
        else: tails[i]=x
    return len(tails)


def check(k,n,bridges=True):
    from model import u,y,lattice_words,content
    m=k//2; N=2*n; started=time.monotonic()
    count=fixed=positive=negative=0
    targets=set()
    for h in histories(m,N):
        count+=1
        parity=sum(c==0 for c,x,y in h)%2
        positive+=not parity; negative+=parity
        data=skeleton(h,m)
        # Check the planar lemma for ALL components, including canceled ones.
        states,adj,edges,components,dloops=data
        for _,verts,marks in components:
            assert len({vertex_color(edges[eid][0],states) for eid in marks})<=1
        hh=involution(h,m,data)
        assert involution(hh,m)==h
        if bridges:
            pair=history_to_pair(h,m)
            assert pair_to_history(pair,m)==h
            assert all(lds(inv)<=k for inv in pair)
        if hh!=h:
            assert sum(c==0 for c,x,y in hh)%2 != parity
            continue
        fixed+=1; assert parity==0
        full=unfold(h,m,data)
        assert refold(full)==h
        target=full_to_target(full)
        assert target_to_full(target,k)==full
        subset,P,Q=target
        assert len(subset)==n and len(set(subset))==n
        def ballot(w):
            a=[0]*k
            for i in w:
                a[i]+=1
                assert all(a[j]>=a[j+1] for j in range(k-1))
            return tuple(a)
        assert ballot(P)==ballot(Q)
        assert target not in targets
        targets.add(target)
    expected_total=sum(comb(N,r)*y(r,k)*y(N-r,k) for r in range(N+1))
    expected_fixed=comb(N,n)*u(n,k)
    assert count==expected_total and fixed==expected_fixed
    # Independent exact comparison with the entire explicitly generated target.
    words=lattice_words(n,k)
    by_shape=defaultdict(list)
    for w in words: by_shape[content(w,k)].append(w)
    expected={ (S,P,Q) for S in combinations(range(1,N+1),n)
              for ws in by_shape.values() for P in ws for Q in ws }
    assert targets==expected
    return dict(k=k,n=n,total=count,positive=positive,negative=negative,
                fixed=fixed,target=expected_fixed,seconds=round(time.monotonic()-started,3))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--max-n',type=int,default=5)
    parser.add_argument('--k',type=int,nargs='+',default=[2,4,6])
    parser.add_argument('--no-bridges',action='store_true')
    args=parser.parse_args()
    for k in args.k:
        for n in range(1,args.max_n+1):
            print(check(k,n,not args.no_bridges),flush=True)
