"""Independent brute force over full edge sets (no symmetry reduction), n = 1..6 (default): F(n) = floor((n-1)/4).
Edges: top t_i, bottom b_i (i < n), vertical v_j (j <= n). P1 minimises her boxes, P2 maximises them."""
import sys
from functools import lru_cache
def F(n):
    E = [("t", i) for i in range(n)] + [("b", i) for i in range(n)] + [("v", j) for j in range(n + 1)]
    pos = {e: k for k, e in enumerate(E)}
    box = [(pos["t", i], pos["b", i], pos["v", i], pos["v", i + 1]) for i in range(n)]
    full = (1 << len(E)) - 1
    @lru_cache(None)
    def f(mask, who):
        if mask == full: return 0
        vals = []
        for e in range(len(E)):
            if mask >> e & 1: continue
            m2 = mask | 1 << e
            c = sum(1 for bx in box if e in bx and all(m2 >> x & 1 for x in bx))
            vals.append(((c if who == 1 else 0) + f(m2, who)) if c else f(m2, 3 - who))
        return min(vals) if who == 1 else max(vals)
    return f(0, 1)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 6
for n in range(1, N + 1):
    v = F(n); print(f"n={n} F={v}", flush=True)
    assert v == (n - 1) // 4, f"BRUTE MISMATCH n={n}: {v}"
print("BRUTE PASSED")
