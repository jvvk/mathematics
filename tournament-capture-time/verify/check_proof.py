"""Checks the steps of the proof for general k, where the exact solver is out of reach.
 A  pattern lemma: over all kinds of W-vertex, for every cop set C (up to k vertices, by cell) and every robber vertex z
 B  chain: from every digit position, every joint cop move on the real adjacency matrix; the potential drops by at most 1
 C  cop strategy played on a real tournament against every robber: longest survival
Usage: check_proof.py [mutant]     (jump, notrap, nouniform for B and C; freestart, tight for A)"""
import itertools, sys
from counter import build, layers
mutant = sys.argv[1] if len(sys.argv) > 1 else ""
bad = 0
def report(name, ok, info=""):
    global bad; bad += not ok; print(("PASS " if ok else "FAIL ") + name, info)
CL = (0, 1, 2, "T")
def lemma(k):
    cells = [(a, g) for a in range(k) for g in CL]; types = []
    for bits in itertools.product((0, 1), repeat=4 * k):
        op = dict(zip(cells, bits)); grp = {op[k - 1, g] for g in CL}
        mayt = mutant == "freestart" or any(not op[a, "T"] for a in range(1, k))
        for beatsu in (0, 1):
            if beatsu and (len(grp) > 1 or mutant == "tight" and grp == {0}): continue
            types.append(frozenset([c for c in cells if op[c]] + ["u"] * beatsu + ["t"] * mayt))   # what w may beat
    full = (1 << len(types)) - 1
    beats = {v: sum(1 << i for i, o in enumerate(types) if v in o) for v in cells + ["t", "u"]}
    E = sorted({e for _, e in layers(k)}, key=str); enter = {}
    for e in E:                                     # z in a layer with classes e (or z a twin, e = T..T) can beat w
        m = full
        for a in range(k): m &= beats[a, e[a]]
        enter[e] = full & ~m
    start = frozenset([(a, "T") for a in range(1, k)] + ["t"]); n = 0
    for size in range(k + 1):
        for C in itertools.combinations(cells + ["t", "u"], size):
            m = full; C = frozenset(C)
            for v in C: m &= beats[v]
            if (m == 0) != (C == start): return False, f"W, C={set(C)}"
            for e in E:
                n += 1; blocked = C == start or C == frozenset((a, e[a]) for a in range(k))
                if ((m & enter[e]) == 0) != blocked: return False, f"e={e} C={set(C)}"
    return True, f"{len(types)} kinds, {n} pairs"
for k in (2, 3, 4) if mutant in ("", "freestart", "tight") else (): report(f"A k={k}", *lemma(k))
def play(k, N, J, W):
    V, A = build(k, N, J, W, 7, mutant); ix = {v: i for i, v in enumerate(V)}; n = len(V)
    O = [{j for j in range(n) if A[i][j]} | {i} for i in range(n)]
    cl = lambda p: "T" if p == N else p % 3
    pos = lambda c: tuple(ix["p", a, x] for a, x in enumerate(c)); Q = (N + 1) ** k
    val = lambda c: sum(x * (N + 1) ** a for a, x in enumerate(c))
    digits = {pos(c): c for c in itertools.product(range(N + 1), repeat=k)}
    start = frozenset([ix["t"]] + [ix["p", a, N] for a in range(1, k)])
    def step(c):
        f = next((a + 1 for a in range(k) if c[a]), k + 1)
        return f, tuple("T" if a < f - 1 else cl(c[a] - (a == f - 1)) for a in range(k))
    # B
    ok, moves = True, 0
    for P, c in digits.items():
        l = step(c)
        for D in itertools.product(*(O[p] for p in P)):
            if frozenset(D) == start: ok = False
            d = digits.get(tuple(sorted(D)))
            if d is None or tuple(map(cl, d)) != l[1]: continue
            moves += 1; m = step(d); zero = not any(d)
            if not any(c): ok &= d == (N,) * k
            else: ok &= val(d) >= val(c) - 1
            for j in range(J + 1):
                if j - zero < 0: continue
                x, y = ix["r", l, j], ix["r", m, j - zero]
                ok &= bool(A[x][y]) and not any(y in O[q] for q in D)
    report(f"B k={k} N={N} J={J}", ok, f"{moves} critical moves")
    # C: the cops count down; if the robber steps onto group k they spring the trap
    dom = lambda C: set().union(*(O[c] for c in C)); allv = set(range(n)); ok = True; far = 0
    Z = allv - dom(start); rnd = 0; c = None
    while Z:
        rnd += 1
        if rnd > 2 * Q * (J + 1): ok = False; break
        if c is None: ok &= ix["p", 0, N] in O[ix["t"]]; c = (N,) * k
        else:
            d = tuple((x - 1) % (N + 1) if all(y == 0 for y in c[:a]) else x for a, x in enumerate(c))
            ok &= all(y in O[x] for x, y in zip(pos(c), pos(d))); c = d
        D = dom(pos(c)); Z = {y for z in Z if z not in pos(c) for y in O[z] if y not in D}
        for q in [z for z in Z if V[z][0] == "p"]:
            ok &= V[q][1] == k - 1; Z.discard(q); top = c[-1] if c[-1] >= N - 1 else N
            last = pos(c)[-1]; new = ix["p", k - 1, top]
            ok &= ix["u"] in O[pos(c)[0]] and new in O[last] and O[q] <= O[ix["u"]] | O[new]; far = max(far, rnd + 2)
    total = max(rnd + 1, far) if ok else None      # robber cornered after round rnd is caught in round rnd + 1
    report(f"C k={k} N={N} J={J}", ok and total == Q * (J + 1) + 1, f"n={n}, longest survival {total}, formula {Q*(J+1)+1}")
for a in [] if mutant in ("freestart", "tight") else [(2, 2, 1, 80), (2, 5, 1, 80), (2, 8, 0, 80), (3, 2, 1, 100), (3, 5, 0, 60)]: play(*a)
print("ALL PASS" if not bad else f"{bad} FAILED"); sys.exit(bool(bad))
