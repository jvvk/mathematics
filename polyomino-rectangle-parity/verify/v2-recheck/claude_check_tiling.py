"""Independent check: a rectangle of labels uses each free hole-free n-omino exactly once."""
import sys
from collections import defaultdict, deque

def canon(cells):
    best = None
    for f in range(8):
        pts = []
        for r, c in cells:
            for _ in range(f % 4): r, c = c, -r
            if f >= 4: c = -c
            pts.append((r, c))
        mr = min(p[0] for p in pts); mc = min(p[1] for p in pts)
        t = tuple(sorted((r - mr, c - mc) for r, c in pts))
        if best is None or t < best: best = t
    return best

def connected(s):
    s = set(s); start = next(iter(s)); seen = {start}; q = deque([start])
    while q:
        r, c = q.popleft()
        for d in ((1,0),(-1,0),(0,1),(0,-1)):
            p = (r+d[0], c+d[1])
            if p in s and p not in seen: seen.add(p); q.append(p)
    return len(seen) == len(s)

def holefree(s):
    s = set(s); rs = [p[0] for p in s]; cs = [p[1] for p in s]
    R0, R1, C0, C1 = min(rs)-1, max(rs)+1, min(cs)-1, max(cs)+1
    start = (R0, C0); seen = {start}; q = deque([start])
    while q:
        r, c = q.popleft()
        for d in ((1,0),(-1,0),(0,1),(0,-1)):
            p = (r+d[0], c+d[1])
            if R0 <= p[0] <= R1 and C0 <= p[1] <= C1 and p not in s and p not in seen:
                seen.add(p); q.append(p)
    return len(seen) + len(s) == (R1-R0+1)*(C1-C0+1)

def enumerate_free_holefree(n):
    level = {canon([(0,0)])}
    for _ in range(n-1):
        nxt = set()
        for P in level:
            S = set(P)
            for r, c in P:
                for d in ((1,0),(-1,0),(0,1),(0,-1)):
                    p = (r+d[0], c+d[1])
                    if p not in S: nxt.add(canon(list(S | {p})))
        level = nxt
    return {P for P in level if holefree(P)}

path, n = sys.argv[1], int(sys.argv[2])
rows = [l.split() for l in open(path) if l.strip()]
W = len(rows[0]); assert all(len(r) == W for r in rows), "not rectangular"
parts = defaultdict(list)
for i, row in enumerate(rows):
    for j, lab in enumerate(row): parts[lab].append((i, j))
print(f"{len(rows)} x {W}, {len(parts)} labels")
shapes = set()
for lab, cells in parts.items():
    assert len(cells) == n, f"label {lab} size {len(cells)}"
    assert connected(cells), f"label {lab} disconnected"
    assert holefree(cells), f"label {lab} has a hole"
    k = canon(cells); assert k not in shapes, f"label {lab} repeats a shape"; shapes.add(k)
ref = enumerate_free_holefree(n)
print("reference hole-free free count:", len(ref))
assert shapes == ref, f"missing {len(ref - shapes)}, extra {len(shapes - ref)}"
print("OK: every free hole-free", n, "-omino exactly once")
