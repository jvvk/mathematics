"""Independent of grow.cpp/nauty: trees from networkx, e(tree) by rank polynomials, e(P + x<y) from one ideal DP,
isomorphism by VF2, #Aut by VF2. usage: second.py n T"""
import sys
from collections import defaultdict
from math import comb
import networkx as nx, numpy as np
from networkx.algorithms.isomorphism import DiGraphMatcher
n, T = int(sys.argv[1]), int(sys.argv[2]); M = 1 << (n - 1); ors = np.arange(M)
def tree_counts(par, order):
    # poly[v][:,i] = number of orders of the subtree of v with v in position i, per orientation
    ch = defaultdict(list)
    for v in order[1:]: ch[par[v]].append(v)
    idx = {v: i for i, v in enumerate(order[1:])}; poly = {}
    for v in reversed(order):
        a = np.ones((M, 1), dtype=np.int64)
        for u in ch[v]:
            b = poly.pop(u); s, t = a.shape[1], b.shape[1]
            pre = np.concatenate([np.zeros((M, 1), np.int64), b.cumsum(1)], 1)     # pre[j] = u among first j
            below = (ors >> idx[u] & 1).astype(bool)[:, None]                      # bit set: u < v
            c = np.zeros((M, s + t), np.int64)
            for j in range(t + 1):                                                 # j elements of u's part before v
                g = np.where(below, pre[:, [j]], pre[:, [t]] - pre[:, [j]])
                for i in range(s): c[:, i + j] += a[:, i] * g[:, 0] * comb(i + j, j) * comb(s - 1 - i + t - j, t - j)
            a = c
        poly[v] = a
    return poly[order[0]].sum(1), idx
full = (1 << n) - 1; masks = np.arange(1 << n)
pc = np.array([bin(m).count("1") for m in range(1 << n)]); layers = [masks[pc == k] for k in range(n + 1)]
def analyse(dn):
    """e and matrix B[x][y] = number of linear extensions with x before y"""
    lo = np.zeros(1 << n, np.int64); hi = np.zeros(1 << n, np.int64); lo[0] = 1; hi[full] = 1
    ok = [((masks >> v & 1) == 0) & ((dn[v] & ~masks) == 0) for v in range(n)]
    for k in range(n):
        L = layers[k]
        for v in range(n):
            S = L[ok[v][L]]; lo[S | 1 << v] += lo[S]
    for k in range(n - 1, -1, -1):
        L = layers[k]
        for v in range(n):
            S = L[ok[v][L]]; hi[S] += hi[S | 1 << v]
    B = np.zeros((n, n), np.int64)
    for x in range(n):
        S = masks[ok[x]]; w = lo[S] * hi[S | 1 << x]
        for y in range(n):
            if y != x: B[x, y] = w[(S >> y & 1) == 0].sum()
    return int(lo[full]), B
def graph(dn):
    g = nx.DiGraph(); g.add_nodes_from(range(n)); g.add_edges_from((u, v) for v in range(n) for u in range(n) if dn[v] >> u & 1); return g
buckets = defaultdict(list); total = 0; best = (0, None)
def nautinv(B): return tuple(sorted(tuple(sorted(B[x].tolist())) for x in range(n)))
def aut(g, B):
    col = [tuple(sorted(B[x].tolist())) for x in range(n)]
    # twins multiply out; VF2 on the quotient with colours
    cl = {}
    for v in range(n): cl.setdefault((frozenset(g.pred[v]), frozenset(g.succ[v])), []).append(v)
    reps = [c[0] for c in cl.values()]; size = {c[0]: len(c) for c in cl.values()}
    h = g.subgraph(reps).copy()
    for v in reps: h.nodes[v]["c"] = (size[v], col[v])
    a = sum(1 for _ in DiGraphMatcher(h, h, node_match=lambda p, q: p["c"] == q["c"]).isomorphisms_iter())
    for s in size.values():
        for i in range(2, s + 1): a *= i
    return a
def add(dn, out):
    global total, best
    e, B = analyse(dn); g = graph(dn); key = nautinv(B)
    if any(nx.is_isomorphic(g, h) for h in buckets[key]): return
    assert e >= T; buckets[key].append(g); total += 1; a = aut(g, B); assert e % a == 0
    if e // a > best[0]: best = (e // a, dn)
    out.append((dn, e, B))
fr = []; labelled = 0
for t in nx.nonisomorphic_trees(n):
    par = {0: None}; order = [0]
    for u, v in nx.bfs_edges(t, 0): par[v] = u; order.append(v)
    cnt, idx = tree_counts(par, order)
    for o in np.nonzero(cnt >= T)[0]:
        labelled += 1; dn = [0] * n
        for v in order[1:]:
            if o >> idx[v] & 1: dn[par[v]] |= 1 << v
            else: dn[v] |= 1 << par[v]
        for k in range(n):
            for v in range(n):
                if dn[v] >> k & 1: dn[v] |= dn[k]
        add(tuple(dn), fr)
print(f"n={n} T={T} oriented kept {labelled} classes {total}", flush=True)
while fr:
    nw = []; seen = set()
    for dn, e, B in fr:
        for x in range(n):
            for y in range(n):
                if x == y or dn[y] >> x & 1 or dn[x] >> y & 1 or B[x, y] < T: continue
                if dn[x] & ~dn[y] or any(dn[z] >> y & 1 and not dn[z] >> x & 1 for z in range(n)): continue
                q = list(dn); q[y] |= 1 << x; q = tuple(q)
                if q not in seen: seen.add(q); add(q, nw)
    fr = nw
print(f"TOTAL {total} best f {best[0]}")
