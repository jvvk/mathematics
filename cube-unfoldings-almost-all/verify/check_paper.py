"""Checks of the finite statements in the paper. Standard library only. Exit code 1 on any failure.
1 example of Figure 1; 2 the switch identities of Section 5, and the example M=20 where the slots collide; 3 every unfolding with d <= 4 has a labelling with one label per slot;
4 Table 1 against the OEIS b-file values (optional argument: path to b091159.txt);
5 Lemma 2.1 and Lemma 2.2 on every tree with d = 3 and a sample with d = 4, 5; 6 planted errors, each of which must be caught."""
import sys, itertools, random
from math import log, exp, lgamma
slot = lambda z, M: min(z % M, (-1 - z) % M)

def example():
    P = [(0,0),(1,0),(1,1),(1,2),(1,3),(2,0)]
    lab = [(5*x+y+1) % 12 for x, y in P]
    assert lab == [1,6,7,8,9,11] and len({slot(z,12) for z in lab}) == 6
    phi = lambda v: (5*v[0]+v[1]) % 12
    t = (-1,2); assert phi(t) == 9
    img = [phi(p) for p in P] + [phi((t[0]-x, t[1]-y)) for x, y in P]
    assert sorted(img) == list(range(12))

def switch():
    rnd = random.Random(1)
    for _ in range(20000):
        M = 4*rnd.randint(2,60); A,B,j,k = (rnd.randrange(M) for _ in range(4))
        x = j-k-1-B; y = A-x; S = []
        for p,q,use in ((2*j,-1-j-k,2*j),(-1-2*k,j+k,2*k)):
            assert (x+y-A) % M == 0 and (p+q-x-B) % M == 0 and slot(p,M) == slot(use,M)
            S.append([slot(x,M),slot(y,M),slot(q,M)])
        assert S[0] == S[1] == [slot(k+B-j,M),slot(k+A+B+1-j,M),slot(k+j,M)]

def collision():
    """M=20, ends [2] and [12]: q uses one of the two ends for every j,k; and usable switches do exist for M=40."""
    M = 20; J = [j for j in range(M) if slot(2*j,M) == slot(2,M)]; K = [k for k in range(M) if slot(2*k,M) == slot(12,M)]
    assert J and K and all(slot(j+k,M) in (slot(2,M),slot(12,M)) for j in J for k in K)
    M = 40; five = lambda A,B,j,k: {slot(v,M) for v in (2*j,2*k,k+B-j,k+A+B+1-j,k+j)}
    assert any(len(five(3,8,1,k)) == 5 for k in range(M))

def small_switch():
    """the worked example in Section 5: M=12, A=2, B=4, j=1, k=0"""
    x, y = 8, 6
    assert (x+y-2) % 12 == 0 and all((p+q-x-4) % 12 == 0 for p, q in ((2,10),(11,1)))
    assert [slot(2,12), slot(10,12)] == [2,1] and [slot(11,12), slot(1,12)] == [0,1]

def tree_from_word(w, n):
    deg = [1+w.count(i) for i in range(n)]; E = []
    for a in w:
        l = deg.index(1); E.append((l,a)); deg[l] -= 1; deg[a] -= 1
    return E + [tuple(i for i in range(n) if deg[i] == 1)]

def path(E, n, a, b):
    adj = [[] for _ in range(n)]
    for u,v in E: adj[u].append(v); adj[v].append(u)
    par = {a: None}; todo = [a]
    while todo:
        u = todo.pop()
        for v in adj[u]:
            if v not in par: par[v] = u; todo.append(v)
    P = [b]
    while P[-1] != a: P.append(par[P[-1]])
    return P[::-1]

def rank_mod(rows, p):
    rows = [[x % p for x in r] for r in rows]; rk = 0
    for c in range(len(rows[0])):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]; inv = pow(rows[rk][c], -1, p)
        rows[rk] = [x*inv % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]: rows[i] = [(x-rows[i][c]*y) % p for x,y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def labels_ok(d, E, pos, p=10007):
    """Lemma 2.1: distance and equal end steps. Lemma 2.2: the pair equations hold for every coordinate and have a
    solution space of dimension d, the number of affine functions."""
    n = 2*d; sub = lambda a,b: tuple(x-y for x,y in zip(a,b)); rows = []
    for a in range(n):
        for b in range(a):
            P = path(E,n,a,b)
            if sum(map(abs, sub(pos[a],pos[b]))) != len(P)-1: return False
    for v in range(0,n,2):
        P = path(E,n,v,v+1)
        if sub(pos[P[1]],pos[P[0]]) != sub(pos[P[-1]],pos[P[-2]]): return False
        r = [0]*n; r[v] += 1; r[v+1] += 1; r[P[1]] -= 1; r[P[-2]] -= 1; rows.append(r)
        if any(sum(c*pos[i][k] for i,c in enumerate(r)) for k in range(d-1)): return False
    return n-rank_mod(rows,p) == d

def lemmas():
    rnd = random.Random(2); legal = lambda E: not any(a^1 == b for a,b in E); count = 0
    for E in trees(6):
        if legal(E): assert labels_ok(3, E, roll(3,E)); count += 1
    for d in (4,5):
        done = 0
        while done < 200:
            E = tree_from_word([rnd.randrange(2*d) for _ in range(2*d-2)], 2*d)
            if legal(E): assert labels_ok(d, E, roll(d,E)); done += 1; count += 1
    print(f"Lemmas 2.1 and 2.2 hold on {count} trees")

def planted():
    """wrong versions of the claims; each must fail"""
    P = [(0,0),(1,0),(1,1),(1,2),(1,3),(2,0)]
    assert len({slot(4*x+y+1,12) for x,y in P}) < 6                      # another linear form misses a slot
    assert len({min(z % 12, -z % 12) for z in (5*x+y+1 for x,y in P)}) < 6   # slots {z,-z} instead of {z,-1-z}
    E = [(0,2),(2,1),(2,4),(4,3),(0,5)]; pos = roll(3,E); assert labels_ok(3,E,pos)
    bad = list(pos); bad[1] = tuple(-x for x in bad[1]); assert not labels_ok(3,E,bad)     # far member behind, not ahead
    assert label([(0,),(1,),(2,),(8,)],2) is None                       # two cells that always get equal labels modulo 8
    print("planted errors are caught")

def trees(n):
    for w in itertools.product(range(n), repeat=n-2):
        deg = [1+w.count(i) for i in range(n)]; E = []
        for a in w:
            l = deg.index(1); E.append((l,a)); deg[l] -= 1; deg[a] -= 1
        E.append(tuple(i for i in range(n) if deg[i] == 1)); yield E

def roll(d, E):
    """facets 0..2d-1, opposite = xor 1; root 0 with facet 2i in direction +e_i"""
    adj = [[] for _ in range(2*d)]
    for a,b in E: adj[a].append(b); adj[b].append(a)
    pos = {0:(0,)*(d-1)}; stack = [(0,{f:((f//2)-1, 1-2*(f%2)) for f in range(2,2*d)})]
    while stack:
        u, face = stack.pop()
        for v in adj[u]:
            if v in pos: continue
            ax, sg = face[v]; q = list(pos[u]); q[ax] += sg; pos[v] = tuple(q)
            g = dict(face); del g[v], g[v^1]; g[u] = (ax,-sg); g[u^1] = (ax,sg); stack.append((v,g))
    return [pos[i] for i in range(2*d)]

def label(cells, d):
    M = 4*d; m = d-1
    for h in itertools.product(range(M), repeat=m):
        vals = [sum(a*b for a,b in zip(h,c)) % M for c in cells]
        if len(set(vals)) < 2*d: continue
        for c in range(M):
            if len({slot(v+c,M) for v in vals}) == 2*d: return h, c
    return None

def canon(cells, m):
    best = None
    for perm in itertools.permutations(range(m)):
        for sg in itertools.product((1,-1), repeat=m):
            Q = [tuple(sg[i]*c[perm[i]] for i in range(m)) for c in cells]
            lo = [min(q[i] for q in Q) for i in range(m)]
            Q = tuple(sorted(tuple(q[i]-lo[i] for i in range(m)) for q in Q))
            if best is None or Q < best: best = Q
    return best

def small():
    for d, want in ((2,1),(3,11),(4,261)):
        seen = {}; raw = set(); legal = 0
        for E in trees(2*d):
            if any(a^1 == b for a,b in E): continue
            legal += 1; cells = roll(d,E); assert len(set(cells)) == 2*d
            lo = [min(c[i] for c in cells) for i in range(d-1)]
            key = tuple(sorted(tuple(c[i]-lo[i] for i in range(d-1)) for c in cells))
            if key in raw: continue
            raw.add(key); seen.setdefault(canon(cells,d-1), cells)
        bad = [k for k in seen if label(seen[k],d) is None]
        print(f"d={d}: {legal} trees, {len(seen)} shapes, without labelling: {len(bad)}")
        assert len(seen) == want and not bad and legal == round((2*d)**(2*d-2)*(1-1/d)**d)

def table(path):
    want = {4:.9668,6:.9450,10:.9658,20:.9829,50:.9932,100:.9966}
    L = -1+exp(-2)/2+exp(-4)/4; got = {}
    for line in open(path):
        f = line.split()
        if len(f) == 2 and f[0].isdigit() and int(f[0]) in want:
            d = int(f[0]); got[d] = exp(log(int(f[1]))+d*log(2)+lgamma(d+1)-(2*d-2)*log(2*d)-L)
    assert set(got) == set(want) and all(round(got[d],4) == want[d] for d in want), got
    print("Table 1 agrees")

if __name__ == "__main__":
    example(); switch(); collision(); small_switch(); print("example and switch agree"); lemmas(); planted(); small()
    if len(sys.argv) > 1: table(sys.argv[1])
    print("ALL CHECKS PASS")
