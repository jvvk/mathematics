"""Independent check: connected triangle-free graphs, min degree >= 3, from geng (graph6 on stdin).
Report any alpha-critical one (every edge deletion raises alpha) with defect n - 2*alpha <= 3."""
import sys
from functools import lru_cache

def parse(g6: str) -> tuple[int, list[int]]:
    data = [ord(c) - 63 for c in g6.strip()]
    n = data[0]; bits = []
    for v in data[1:]:
        bits.extend((v >> k) & 1 for k in range(5, -1, -1))
    adj = [0] * n; i = 0
    for j in range(1, n):
        for k in range(j):
            if bits[i]: adj[j] |= 1 << k; adj[k] |= 1 << j
            i += 1
    return n, adj

def alpha(adj: list[int], cand: int) -> int:
    if not cand: return 0
    v = (cand & -cand).bit_length() - 1
    # branch: exclude v, or include v
    nb = adj[v] & cand
    if nb == 0:  # v isolated in cand: take it
        return 1 + alpha(adj, cand & ~(1 << v))
    return max(alpha(adj, cand & ~(1 << v)), 1 + alpha(adj, cand & ~(1 << v) & ~nb))

total = bad = 0; defects: dict[int, int] = {}
for line in sys.stdin:
    n, adj = parse(line); total += 1
    full = (1 << n) - 1; a = alpha(adj, full); d = n - 2 * a
    if d > 3: continue
    crit = True
    for u in range(n):
        for v in range(u + 1, n):
            if adj[u] >> v & 1:
                adj[u] ^= 1 << v; adj[v] ^= 1 << u
                if alpha(adj, full) == a: crit = False
                adj[u] ^= 1 << v; adj[v] ^= 1 << u
                if not crit: break
        if not crit: break
    if crit:
        bad += 1; print("CRITICAL", n, a, d, line.strip())
    defects[d] = defects.get(d, 0) + 1
print(f"graphs={total} low-defect(<=3)={defects} critical_low_defect={bad}", file=sys.stderr)

if total == 0 or bad:
    sys.exit(1)
