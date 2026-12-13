"""Independent recheck of the sharp-loss example: Z = Cay(Z13,{±1,±5}); c(Z-{01,23}) and c(Z-{0,1}-23), and F2 Betti numbers
of the matching complex of Z-{0,1}-23."""
import itertools
n = 13
E = sorted({tuple(sorted((i, (i + s) % n))) for i in range(n) for s in (1, 5)})
def cover(V, Es):
    V = list(V)
    for r in range(len(V), -1, -1):
        for I in itertools.combinations(V, r):
            Is = set(I)
            if not any(a in Is and b in Is for a, b in Es): return len(V) - r
E1 = [e for e in E if e not in [(0, 1), (2, 3)]]
c1 = cover(range(n), E1); print("c(Z-{01,23}) =", c1); assert c1 == 8
V2 = [v for v in range(n) if v not in (0, 1)]; E2 = [e for e in E if not set(e) & {0, 1} and e != (2, 3)]
c2 = cover(V2, E2); print("c(Z-{0,1}-23) =", c2, "edges", len(E2)); assert c2 == 6
M = {0: [frozenset()]}; k = 0
while M[k]:
    nxt = set()
    for m in M[k]:
        used = {v for i in m for v in E2[i]}
        for i, e in enumerate(E2):
            if (not m or i > max(m)) and not (set(e) & used): nxt.add(m | {i})
    k += 1; M[k] = sorted(nxt, key=sorted)
sizes = {k: len(v) for k, v in M.items() if v}
def rank(rows):
    piv = {}; r = 0
    for x in rows:
        while x:
            h = x.bit_length() - 1
            if h in piv: x ^= piv[h]
            else: piv[h] = x; r += 1; break
    return r
rk = {}
for k in sizes:
    if k:
        pos = {m: i for i, m in enumerate(M[k - 1])}
        rk[k] = rank([sum(1 << pos[m - {i}] for i in m) for m in M[k]])
betti = {k - 1: sizes[k] - rk[k] - rk.get(k + 1, 0) for k in sizes if k}
print("sizes", sizes, "reduced Betti by dim", betti)
assert [betti[d] for d in sorted(betti)] == [0, 0, 1, 14, 0], betti
