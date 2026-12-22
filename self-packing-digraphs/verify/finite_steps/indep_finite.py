"""Independent re-check (Claude) of the two finite proof steps in Codex's round-2 proof.
Shares no code with types.py / four.py.

A. Two path types (a,b),(c,d) with a!=c, b!=d over hubs: there exist type choices X_i (for x_i) and Y_j (for y_j)
   on the endpoint hubs with no conflict, where conflict(i,j) iff (i in start(Y_j) and j in end(X_i)) or
   (i in end(Y_j) and j in start(X_i)); x_i of type (p,q) means p->x_i->q.
B. Four vertices of F, each of total degree exactly 3 in F. Some centre x among them admits preimages in the four
   for all its F-neighbours with no arc carried to an arc, for EVERY possible configuration of x's outside
   neighbours (exact: outside degree split into single/double neighbours) and arcs among the neighbours
   (internal-outside arcs capped by remaining degree; outside-outside arbitrary).
"""
from itertools import product, permutations, combinations

def partA() -> int:
    bad = 0
    for a, b, c, d in product(range(4), repeat=4):
        if a == c or b == d:
            continue
        hubs = sorted({a, b, c, d})
        T = [(a, b), (c, d)]
        ok = False
        for X in product(T, repeat=len(hubs)):
            for Y in product(T, repeat=len(hubs)):
                if all(not ((i == Y[jj][0] and j == X[ii][1]) or (i == Y[jj][1] and j == X[ii][0]))
                       for ii, i in enumerate(hubs) for jj, j in enumerate(hubs)):
                    ok = True; break
            if ok: break
        bad += not ok
    return bad

def partB():
    V = range(4)
    pairs = [(u, v) for u in V for v in V if u != v]
    tested = failed = 0
    for mask in range(1 << 12):
        F = {pairs[i] for i in range(12) if mask >> i & 1}
        deg = [sum(v in e for e in F) for v in V]
        if max(deg) > 3:
            continue
        tested += 1
        if not any(centre_ok(F, deg, x) for x in V):
            failed += 1
    return tested, failed

def centre_ok(F, deg, x) -> bool:
    inn = sorted({v for e in F if x in e for v in e if v != x})
    c = 3 - deg[x]
    # outside neighbours: k doubles and c-2k singles
    for k in range(c // 2 + 1):
        r = k + (c - 2 * k)
        outs = list(range(10, 10 + r))
        N = inn + outs
        fixed = {e for e in F if e[0] in inn and e[1] in inn}
        free = [(u, v) for u in N for v in N if u != v and (u in outs or v in outs)]
        for m in range(1 << len(free)):
            A = fixed | {free[i] for i in range(len(free)) if m >> i & 1}
            if any(sum(v in e for e in A if (e[0] in outs) != (e[1] in outs)) > 3 - deg[v] for v in inn):
                continue
            if not any(all((pre[N.index(u)], pre[N.index(v)]) not in F for (u, v) in A)
                       for pre in permutations(range(4), len(N))):
                return False
    return True

if __name__ == "__main__":
    import sys
    a = partA()
    tested, failed = partB()
    print("A: two-type configurations failing:", a)
    print("B: four-vertex tested %d failed %d" % (tested, failed))
    # Expected: A has no failure; B tests exactly 1230 configurations with no failure.
    if not (a == 0 and tested == 1230 and failed == 0):
        print("FAIL: expected A 0 failures and B 1230 tested with 0 failed", file=sys.stderr)
        sys.exit(1)
