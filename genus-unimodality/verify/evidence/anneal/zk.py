import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
"""Exact Z for forests given as nested multisets, via Kronecker-packed big integers.
node = (r, ((child, mult), ...)): r pendant leaves plus mult copies of each non-leaf child subtree.
forest = tuple of (node, mult).  (a,b) recurrence: a = prod (a_i+2 b_i), S = prod 2(a_i+b_i), b = x (S - a).
a = weight of edge subsets in which the root is missed by some maximum matching, b = the rest (Chen-Yang Lemma 1)."""
import itertools, random

def edges(node):
    r, ch = node
    return r + sum(m * (1 + edges(c)) for c, m in ch)

def ab(node, W):
    r, ch = node
    A = 1; S = 1 << r
    for c, m in ch:
        a, b = ab(c, W)
        A *= pow(a + 2 * b, m)
        S *= pow(2 * (a + b), m)
    return A, (S - A) << W

def unpack(P, W):
    mask = (1 << W) - 1; out = []
    while P:
        out.append(P & mask); P >>= W
    return out

def Zforest(forest):
    E = sum(m * edges(t) for t, m in forest)
    W = E + 8
    P = 1
    for t, m in forest:
        a, b = ab(t, W)
        P *= pow(a + b, m)
    c = unpack(P, W)
    assert sum(c) == 1 << E
    return c

def valley(c):
    """(V, k): V = max over interior k of min(c[k-1],c[k+1])/c[k]; non-unimodal iff V > 1 (no internal zeros)."""
    best = (0.0, -1)
    for k in range(1, len(c) - 1):
        lo = min(c[k - 1], c[k + 1])
        v = lo / c[k] if lo < c[k] * 10 else 10.0
        if v > best[0]: best = (v, k)
    return best

def is_unimodal(c):
    k = 0
    while k + 1 < len(c) and c[k + 1] >= c[k]: k += 1
    while k + 1 < len(c) and c[k + 1] <= c[k]: k += 1
    return k == len(c) - 1

def is_lc(c):
    return all(c[k] * c[k] >= c[k - 1] * c[k + 1] for k in range(1, len(c) - 1))

def var(c):
    t = sum(c); m1 = sum(k * x for k, x in enumerate(c)); m2 = sum(k * k * x for k, x in enumerate(c))
    return (m2 * t - m1 * m1) / (t * t)

# ---------- brute-force validation ----------
def expand(node, adj, v):
    r, ch = node
    for _ in range(r):
        u = len(adj); adj.append([]); adj[v].append(u)
    for c, m in ch:
        for _ in range(m):
            u = len(adj); adj.append([]); adj[v].append(u); expand(c, adj, u)

def brute(forest):
    adj = [[]]  # vertex 0 = dummy super-root, its edges are not real
    roots = []
    for t, m in forest:
        for _ in range(m):
            u = len(adj); adj.append([]); roots.append(u); expand(t, adj, u)
    E = [(v, u) for v in range(1, len(adj)) for u in adj[v]]
    out = {}
    for mask in range(1 << len(E)):
        present = set(E[i] for i in range(len(E)) if mask >> i & 1)
        mu = 0
        def go(v):  # returns True if v free
            nonlocal mu
            free = True
            for u in adj[v]:
                f = go(u)
                if f and free and (v, u) in present:
                    free = False; mu += 1
            return free
        for rt in roots: go(rt)
        out[mu] = out.get(mu, 0) + 1
    return [out.get(k, 0) for k in range(max(out) + 1)]

def rand_node(rng, depth, budget):
    r = rng.randint(0, 3)
    ch = []
    if depth > 0:
        for _ in range(rng.randint(0, 2)):
            ch.append((rand_node(rng, depth - 1, budget), rng.randint(1, 2)))
    return (r, tuple(ch))

if __name__ == "__main__":
    rng = random.Random(1); n = 0
    while n < 300:
        f = tuple((rand_node(rng, 3, 0), rng.randint(1, 2)) for _ in range(rng.randint(1, 2)))
        E = sum(m * edges(t) for t, m in f)
        if E > 14 or E == 0: continue
        assert Zforest(f) == brute(f), f
        n += 1
    print("zk.py: packed recurrence == brute force over all edge subsets on", n, "random forests with <= 14 edges")
    # Chen-Yang T_{s,r}: count of non-log-concave (r<24, s<90) must be 371 (round 1), all unimodal
    bad = [(s, r) for r in range(1, 24) for s in range(1, 90)
           if not is_lc(Zforest((((0, (((r, ()), s),)), 1),)))]
    print("T_{s,r} non-LC count (r<24,s<90):", len(bad), "min s:", min(bad), "all unimodal:",
          all(is_unimodal(Zforest((((0, (((r, ()), s),)), 1),))) for s, r in bad))
