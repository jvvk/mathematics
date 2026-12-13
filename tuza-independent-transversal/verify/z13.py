"""Independent recomputation of the Cay(Z13,{±1,±5}) facts used in Codex round-2 §3 (and round 1's obstruction):
triangle-free, 4-regular, alpha=4, c=9, c(Q-e)=8 for every edge, c(Q-{u,v})=7 for every edge uv,
matching counts by size, and reduced F2 Betti numbers of the matching complex."""
import itertools
n = 13
E = sorted({tuple(sorted((i, (i + s) % n))) for i in range(n) for s in (1, 5)})
adj = {v: set() for v in range(n)}
for u, w in E: adj[u].add(w); adj[w].add(u)
assert all(len(adj[v]) == 4 for v in adj) and all(not (adj[u] & adj[w]) for u, w in E)

def cover(V, Es):  # vertex cover number by brute force over independent sets
    V = list(V); best = 0
    for r in range(len(V) + 1):
        ok = False
        for I in itertools.combinations(V, r):
            Is = set(I)
            if not any(a in Is and b in Is for a, b in Es): ok = True; break
        if ok: best = r
        else: break
    return len(V) - best
c = cover(range(n), E); print("edges", len(E), "c", c)
assert c == 9
ce = {cover(range(n), [f for f in E if f != e]) for e in E}; print("c(Q-e) set", ce); assert ce == {8}
cuv = {cover([v for v in range(n) if v not in e], [f for f in E if not set(f) & set(e)]) for e in E}; print("c(Q-{u,v}) set", cuv); assert cuv == {7}

# matching complex, F2 reduced homology
idx = {e: i for i, e in enumerate(E)}
M = {0: [frozenset()]}
k = 0
while M[k]:
    nxt = set()
    for m in M[k]:
        used = {v for i in m for v in E[i]}
        for i, e in enumerate(E):
            if (not m or i > max(m)) and not (set(e) & used): nxt.add(m | {i})
    k += 1; M[k] = sorted(nxt, key=sorted)
sizes = {k: len(v) for k, v in M.items() if v}; print("matchings by size", sizes)

def rank_f2(rows):
    piv = {}; r = 0
    for x in rows:
        while x:
            h = x.bit_length() - 1
            if h in piv: x ^= piv[h]
            else: piv[h] = x; r += 1; break
    return r
ranks = {}
for k in sizes:
    if k == 0: continue
    pos = {m: i for i, m in enumerate(M[k - 1])}
    rows = []
    for m in M[k]:
        x = 0
        for i in m: x |= 1 << pos[m - {i}]
        rows.append(x)
    ranks[k] = rank_f2(rows)  # augmented boundary from size k to size k-1
betti = {}
for k in sizes:
    if k == 0: continue
    b = sizes[k] - ranks[k] - ranks.get(k + 1, 0)  # reduced Betti in dimension k-1
    betti[k - 1] = b
    print(f"dim {k-1} (size {k}): reduced Betti {b}")
assert [sizes[k] for k in sorted(sizes)] == [1, 26, 247, 1066, 2106, 1664, 351], sizes
assert [betti[d] for d in sorted(betti)] == [0, 0, 0, 1, 52, 0], betti
chi = sum((-1) ** (k - 1) * sizes[k] for k in sizes)  # reduced Euler characteristic, size k in dim k-1
assert chi == sum((-1) ** d * b for d, b in betti.items()) == 51, chi
print("reduced Euler characteristic", chi, "= -1 + 52: all assertions passed")
