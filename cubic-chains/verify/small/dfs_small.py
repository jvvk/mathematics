"""Independent exhaustive search (no solver): cubic chains for 295 <= n <= 384.
For 256 <= n <= 472 vertex 256 has the single neighbour 87, so 256 is an endpoint; DFS from 256 with pruning:
(i) every unvisited vertex keeps >= 1 unvisited-or-current neighbour; (ii) at most one unvisited vertex other than
the current frontier's neighbours may have exactly one such neighbour (the other endpoint). Counts every chain."""
import sys
sys.setrecursionlimit(10000)
CUBES = {t**3 for t in range(1, 30)}

def count_chains(n: int, cap: int = 10**6) -> tuple[int, int]:
    adj = {v: [u for u in range(1, n + 1) if u != v and u + v in CUBES] for v in range(1, n + 1)}
    vis = [False] * (n + 1)
    free = {v: len(adj[v]) for v in adj}      # number of unvisited neighbours
    found = 0; nodes = 0
    def visit(v):
        vis[v] = True
        for u in adj[v]: free[u] -= 1
    def unvisit(v):
        vis[v] = False
        for u in adj[v]: free[u] += 1
    def ok(cur):
        ends = 0
        for v in range(1, n + 1):
            if vis[v]: continue
            links = free[v] + (1 if cur in adj[v] else 0)
            if links == 0: return False
            if links == 1 and cur not in adj[v]:
                ends += 1
                if ends > 1: return False
        return True
    def dfs(cur, depth):
        nonlocal found, nodes
        nodes += 1
        if depth == n: found += 1; return
        if found >= cap: return
        for u in adj[cur]:
            if not vis[u]:
                visit(u)
                if ok(u): dfs(u, depth + 1)
                unvisit(u)
    visit(256)
    if ok(256): dfs(256, 1)
    return found, nodes

EXPECTED = {305: 3, 333: 8}   # chains starting at 256; every other n in 295..384 has none

if __name__ == "__main__":
    ok = True
    for n in range(295, 385):
        f, k = count_chains(n)
        print(n, "chains(from 256)", f, "nodes", k, flush=True)
        ok &= f == EXPECTED.get(n, 0) and f < 10**6          # the cap was never reached
    print("counts as expected (3 at 305, 8 at 333, 0 elsewhere):", ok)
    sys.exit(0 if ok else 1)
