"""Runs the construction of the paper step by step and checks each covering from the definition alone.
Usage: paper_proof.py [small | random SEED COUNT | example]; no argument runs all three with a short random run."""
from __future__ import annotations
import itertools, random, sys
from collections import deque
Arc = tuple[int, int]

def is_covering(n: int, arcs: list[Arc], cover: list[set[int]]) -> bool:
    """The definition; shares nothing with the construction. A loop lies in both semi-cuts."""
    if any(not S or not S <= {1, 2} for S in cover): return False
    for v in range(n):
        cuts = [[S for a, S in zip(arcs, cover) if a[side] == v] for side in (0, 1)]
        if not any(all(sum(i in S for S in cut) % 2 for cut in cuts if cut) for i in (1, 2)): return False
    return True

def distances(adj: dict, root, banned=None) -> tuple[dict, dict]:
    dist, par, Q = {root: 0}, {}, deque([root])
    while Q:
        h = Q.popleft()
        for a, k in adj[h]:
            if k != banned and k not in dist: dist[k] = dist[h] + 1; par[k] = a; Q.append(k)
    return dist, par

def colour(clauses: list) -> dict[int, int]:
    """The clause lemma: every clause ((x,y),(z,w)) gets a bichromatic edge."""
    if not clauses: return {}
    C, rest = clauses[0], clauses[1:]
    x = C[0][0]
    has = lambda F: any(x in e for e in F)
    def residual(F):
        ys = [b if a == x else a for a, b in F if x in (a, b)]
        if len(ys) == 2: assert ys[0] != ys[1]; return tuple(ys)
        return next(e for e in F if x not in e)
    def settle(F, c):
        e = next(e for e in F if x in e); y = e[1] if e[0] == x else e[0]
        c[x] = 1 - c.setdefault(y, 0)
    others = [F for F in rest if has(F)]
    assert len(others) <= 1
    if not others:
        c = colour(rest); settle(C, c); return c
    D = others[0]; rest.remove(D)
    r, r2 = residual(C), residual(D)
    c = colour([(r, r2)] + rest)
    for v in r + r2: c.setdefault(v, 0)
    settle(D if c[r[0]] != c[r[1]] else C, c)
    return c

def construct(n: int, arcs: list[Arc]) -> list[set[int]]:
    H = [(v, s) for v in range(n) for s in (0, 1)]
    adj: dict = {h: [] for h in H}
    for a, (u, w) in enumerate(arcs):
        if u != w: adj[u, 0].append((a, (w, 1))); adj[w, 1].append((a, (u, 0)))
    loops = {v: [a for a, e in enumerate(arcs) if e == (v, v)] for v in range(n)}
    d = {(v, s): 0 if loops[v] and not adj[v, 1 - s] else 1 for v, s in H}
    lab: list = [None] * len(arcs)
    def toggle(K, x, f, q, options):
        """The toggle lemma. options = two (colouring, labels at x) that differ on f in the coordinate read by q."""
        dist, par = distances(adj, q, banned=x)
        assert set(dist) == K - {x}
        for c, psi in options:
            L = {a: [1, 1] for h in K for a, _ in adj[h]} | {a: list(l) for a, l in psi.items()}
            for h in sorted(dist, key=dist.get, reverse=True):
                if h == q: continue
                e = par[h]; i = c[h[0]]
                L[e][i] = (d[h] + sum(L[a][i] for a, _ in adj[h] if a != e)) % 2; L[e][1 - i] = 1
            if all(sum(L[a][c[h[0]]] for a, _ in adj[h]) % 2 == d[h] for h in K): return c, L
        raise AssertionError("toggle failed")
    clauses, comps, seen = [], [], set()
    for h in H:
        if h in seen or not adj[h]: continue
        dist, _ = distances(adj, h); K = set(dist); seen |= K
        l1 = max(K, key=dist.get); d1, _ = distances(adj, l1); l2 = max(K, key=d1.get)
        assert l1 != l2
        even = next((l for l in (l1, l2) if d[l] == 0), None)
        if even: comps.append(("a", K, even)); continue
        if len(K) == 2: comps.append(("c", K, l1)); continue
        pick = next((p, q) for p in adj[l1] for q in adj[l2] if {l1, p[1]} != {l2, q[1]})
        clauses.append(((l1[0], pick[0][1][0]), (l2[0], pick[1][1][0])))
        comps.append(("d", K, ((l1, *pick[0]), (l2, *pick[1]))))
    c0 = colour(clauses); c = {v: c0.get(v, 0) for v in range(n)}
    def unit(i, x, y): L = [0, 0]; L[i] = x; L[1 - i] = y; return L
    def odd(K, l, f, p):                                        # case (b)
        i = c[l[0]]; assert i != c[p[0]]
        return toggle(K, l, f, p, [(c, {a: unit(i, 0, 1) for a, _ in adj[l]} | {f: unit(i, 1, t)}) for t in (0, 1)])[1]
    for kind, K, data in comps:
        if kind == "a":
            e = data; f, q = adj[e][0]; j = c[q[0]]
            if len(adj[e]) == 1:
                opts = [({**c, e[0]: i}, {f: unit(i, 0, 1)}) for i in (j, 1 - j)]
            else:
                g = adj[e][1][0]; i = 1 - j
                opts = [({**c, e[0]: i}, {a: unit(i, 0, 1) for a, _ in adj[e]} | {g: [1, 1], f: unit(i, 1, t)}) for t in (0, 1)]
            c, L = toggle(K, e, f, q, opts)
        elif kind == "c":
            l = data; f, p = adj[l][0]
            L = odd(K, l, f, p) if c[l[0]] != c[p[0]] else {a: unit(c[l[0]], 0, 1) for a, _ in adj[l]} | {f: [1, 1]}
        else:
            L = next(odd(K, l, f, p) for l, f, p in data if c[l[0]] != c[p[0]])
        for a, x in L.items(): lab[a] = x
    for v, A in loops.items():
        for k, a in enumerate(A): lab[a] = [1, 1] if k == 0 and not (adj[v, 0] and adj[v, 1]) else unit(c[v], 0, 1)
    return [{i + 1 for i in (0, 1) if x[i]} for x in lab]

def check(n: int, arcs: list[Arc]) -> None:
    if not is_covering(n, arcs, construct(n, arcs)): raise AssertionError((n, arcs))

def run(mode: str, *args: str) -> None:
    if mode == "example":
        ex = [(0, 1), (0, 1), (2, 1), (2, 1)]
        ok = lambda k: [p for p in itertools.product(range(k), repeat=4) if all(
            any(all(sum(p[a] == i for a in cut) % 2 for cut in cuts) for i in range(k))
            for cuts in ([[0, 1]], [[2, 3]], [[0, 1, 2, 3]]))]
        assert not ok(2) and ok(3) and is_covering(3, ex, [{1, 2}, {2}, {1}, {2}]); check(3, ex)
        print("example: no 2-colouring, a 3-colouring exists, the printed covering is valid")
    elif mode == "small":
        for n, mult, top in ((1, 3, 3), (2, 3, 12), (3, 1, 9), (3, 2, 7), (4, 1, 6)):
            cells, count = list(itertools.product(range(n), repeat=2)), 0
            def rec(k, left, arcs):
                nonlocal count
                if k == len(cells): check(n, arcs); count += 1; return
                for m in range(min(mult, left) + 1): rec(k + 1, left - m, arcs + [cells[k]] * m)
            rec(0, top, []); print(f"n={n}, multiplicity <= {mult}, arcs <= {top}: {count} digraphs, all covered", flush=True)
    else:
        R = random.Random(int(args[0])); N = int(args[1])
        for _ in range(N):
            n = R.randint(2, 14); m = R.randint(1, 2 * n)
            check(n, [(R.randrange(n), R.randrange(n)) for _ in range(m)])
        print(f"random seed {args[0]}: {N} digraphs, all covered")
def main() -> None:
    try:
        if len(sys.argv) > 1: run(*sys.argv[1:])
        else: run("example"); run("small"); run("random", "1", "20000")
    except Exception as e:
        print(f"FAILED: {type(e).__name__} {e}"); sys.exit(1)
if __name__ == "__main__": main()
