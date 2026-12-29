"""Independent recheck of the width-6 exclusion at n = 9 (shares no code with the Codex files).

Claim: one copy of each free hole-free 9-omino does not tile 6 x 1872. In a tiling, delete one tile P; every
edge-component of the rest of the band (P's rows plus one row above and below, full width 6) has size divisible by
gcd(9, 6) = 3. Over the placements that pass, P covers at most side(P) cells of the two long sides, and
sum side(P) must reach 2 * 1872 = 3744.
Usage: python3 band6.py [--mutant nofilter|mod9]
"""
import sys
from collections import Counter, deque

W, N, L = 6, 9, 1872
MUT = sys.argv[sys.argv.index("--mutant") + 1] if "--mutant" in sys.argv else ""

def images(cells):
    out = set()
    for f in range(8):
        pts = []
        for r, c in cells:
            for _ in range(f % 4): r, c = c, -r
            if f >= 4: c = -c
            pts.append((r, c))
        mr = min(p[0] for p in pts); mc = min(p[1] for p in pts)
        out.add(tuple(sorted((r - mr, c - mc) for r, c in pts)))
    return out

def canon(cells): return min(images(cells))

def holefree(s):
    s = set(s); R0 = min(p[0] for p in s) - 1; R1 = max(p[0] for p in s) + 1
    C0 = min(p[1] for p in s) - 1; C1 = max(p[1] for p in s) + 1
    seen = {(R0, C0)}; q = deque(seen)
    while q:
        r, c = q.popleft()
        for p in ((r+1, c), (r-1, c), (r, c+1), (r, c-1)):
            if R0 <= p[0] <= R1 and C0 <= p[1] <= C1 and p not in s and p not in seen: seen.add(p); q.append(p)
    return len(seen) + len(s) == (R1 - R0 + 1) * (C1 - C0 + 1)

def pieces(n):
    level = {((0, 0),)}
    for _ in range(n - 1):
        level = {canon(set(P) | {p}) for P in level for (r, c) in P
                 for p in ((r+1, c), (r-1, c), (r, c+1), (r, c-1)) if p not in P}
    return [P for P in level if holefree(P)]

def components(free):
    free = set(free); sizes = []
    while free:
        st = free.pop(); q = [st]; k = 1
        while q:
            r, c = q.pop()
            for p in ((r+1, c), (r-1, c), (r, c+1), (r, c-1)):
                if p in free: free.remove(p); q.append(p); k += 1
        sizes.append(k)
    return sizes

d = 9 if MUT == "mod9" else 3
side = Counter()
for P in pieces(N):
    best = -1
    for img in images(P):                         # (r, c): c is the transverse coordinate, r runs along the strip
        h = max(p[0] for p in img) + 1; wd = max(p[1] for p in img) + 1
        for sh in range(W - wd + 1):
            cells = {(r, c + sh) for r, c in img}
            band = {(r, c) for r in range(-1, h + 1) for c in range(W)} - cells
            if MUT != "nofilter" and any(k % d for k in components(band)): continue
            best = max(best, sum(1 for _, c in cells if c in (0, W - 1)))
    assert best >= 0, "a piece with no admissible placement"
    side[best] += 1
total = sum(k * v for k, v in side.items())
print("pieces", sum(side.values()), "histogram", dict(sorted(side.items())), "sum", total, "needed", 2 * L)
assert sum(side.values()) == 1248
if total < 2 * L: print("OK: 6 x 1872 is impossible")
else: print("FAIL: the bound does not exclude 6 x 1872"); sys.exit(1)
