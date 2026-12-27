"""Check from the definitions, with no search code shared, that a graph refutes:
'every edge alpha-critical graph without isolated vertices has two disjoint maximum independent sets'.
Every subset of the vertices is examined. Exit 1 on any failure."""
import sys
# F and F+ are the graphs of the paper: corners a1 a2 b1 b2 = 0..3, triangles T11 T12 T21 T22 = 4..15 (a, b, tip), links u w = 16 17,
# extra vertex c = 18. The other three came out of the same search; other19 is F+ with other labels.
GRAPHS = {
 "F": (18, "0-1 0-4 0-7 1-10 1-13 2-3 2-5 2-11 3-8 3-14 4-5 4-6 5-6 6-16 7-8 7-9 8-9 9-17 10-11 10-12 11-12 12-17 13-14 13-15 14-15 15-16"),
 "F+": (19, "0-1 0-4 0-7 1-10 1-13 2-3 2-5 2-11 3-8 3-14 4-5 4-6 5-6 6-16 7-8 7-9 8-9 9-17 10-11 10-12 11-12 12-17 13-14 13-15 14-15 15-16 0-18 1-18 2-18 3-18"),
 "other18": (18, "0-1 0-8 0-14 1-7 1-14 2-7 2-9 2-10 3-11 3-12 3-13 4-10 4-12 4-16 5-6 5-10 5-11 6-13 6-14 7-12 8-17 9-15 9-17 11-16 13-15 15-17"),
 "other19": (19, "0-11 0-13 0-15 0-18 1-2 1-6 1-15 2-5 2-6 3-4 3-5 3-11 3-16 4-9 4-14 5-11 5-12 6-10 7-9 7-17 8-10 8-16 8-18 9-14 11-15 12-13 12-17 13-17 14-15 16-18"),
 "other21": (21, "0-3 0-17 1-2 1-10 1-19 2-14 2-19 3-4 3-6 4-5 4-8 5-8 5-14 6-7 6-16 7-12 7-16 8-15 9-11 9-13 9-18 10-13 10-17 10-20 11-18 11-20 12-19 13-14 13-17 14-20 15-18 16-20"),
}
def check(name, n, text):
    edges = [tuple(map(int, e.split("-"))) for e in text.split()]
    masks = [(1 << a) | (1 << b) for a, b in edges]
    assert len(set(masks)) == len(edges) and all(0 <= a < n and 0 <= b < n and a != b for a, b in edges)
    # for each subset: list which edges lie inside it, stopping at two
    size, zero, one = 0, {}, {}
    for s in range(1 << n):
        inside = -1; many = False
        for i, m in enumerate(masks):
            if s & m == m:
                if inside >= 0: many = True; break
                inside = i
        if many: continue
        k = s.bit_count()
        if inside < 0: zero.setdefault(k, []).append(s)
        else: one.setdefault(k, set()).add(inside)
    alpha = max(zero); maxi = zero[alpha]
    # edge e critical  <=>  some set of alpha+1 vertices contains e and no other edge
    critical = len(one.get(alpha + 1, ())) == len(edges)
    noiso = all(any(m >> v & 1 for m in masks) for v in range(n))
    comp, old = 1, 0
    while comp != old:
        old = comp
        for m in masks:
            if comp & m: comp |= m
    disjoint = sum(1 for i in range(len(maxi)) for j in range(i) if maxi[i] & maxi[j] == 0)
    ok = critical and noiso and disjoint == 0
    print(f"{name}: n={n} edges={len(edges)} alpha={alpha} max sets={len(maxi)} connected={comp == (1<<n)-1} "
          f"all edges critical={critical} no isolated={noiso} disjoint pairs={disjoint} REFUTES={ok}", flush=True)
    return ok
if __name__ == "__main__":
    want = sys.argv[1:] or list(GRAPHS)
    if not all([check(k, *GRAPHS[k]) for k in want]): print("FAILED: a graph does not refute the conjecture"); sys.exit(1)
