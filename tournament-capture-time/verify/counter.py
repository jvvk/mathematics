"""Tournament T(k, N, J, W): k cop digits with values 0..N (N = 2 mod 3), one robber digit 0..J, a start vertex t, a trap u,
twins r*, s*, and W random vertices. Claimed: cop number k, capture time (J+1)(N+1)^k + 1.
Usage: counter.py k N J W SEED [mutant]      prints n and the 0/1 out-adjacency matrix
Mutants: jump (digits may drop by more than 1), notrap (u beaten by group k), notwin (s* removed), top (class T merged with 2),
nouniform (w may beat u with a mixed top group)"""
import itertools, random, sys
def layers(k):
    return [(f, e) for f in range(1, k + 2) for e in itertools.product((0, 1, 2, "T"), repeat=k)
            if all(x == "T" for x in e[:f - 1]) and (f > k or e[f - 1] != "T")]
def build(k, N, J, W, seed, mutant=""):
    assert k >= 2 and N % 3 == 2
    rng = random.Random(seed); coin = lambda: rng.random() < .5
    cl = lambda p: ("T" if mutant != "top" else 2) if p == N else p % 3
    top = cl(N); TT = (top,) * k
    lay = layers(k) if mutant != "top" else sorted({(f, tuple(2 if x == "T" else x for x in e)) for f, e in layers(k)})
    def step(c):          # the layer left open by the digits c
        f = next((a + 1 for a in range(k) if c[a]), k + 1)
        return f, tuple(top if a < f - 1 else cl(c[a] - (a == f - 1)) for a in range(k))
    trans = {(cl2, step(c)) for c in itertools.product(range(N + 1), repeat=k) for cl2 in [tuple(map(cl, c))]}
    tr = lambda l, m: (l[1], m) in trans
    def opens(a, p, l):   # the vertex (a, p) does not beat layer l
        f, e = l
        return p == 0 if a < f - 1 else p >= 1 and cl(p - 1) == e[a] if a == f - 1 else cl(p) == e[a]
    P = [("p", a, i) for a in range(k) for i in range(N + 1)]; R = [("r", l, j) for l in lay for j in range(J + 1)]
    S = ["r*"] if mutant == "notwin" else ["r*", "s*"]
    V = P + ["t", "u"] + S + R + [("w", i) for i in range(W)]; ix = {v: i for i, v in enumerate(V)}
    n = len(V); A = [[0] * n for _ in V]
    def arc(x, y, yes=True):
        i, j = (ix[x], ix[y]) if yes else (ix[y], ix[x])
        assert i != j and not A[i][j] and not A[j][i], (x, y); A[i][j] = 1
    for _, a, i in P:
        for j in range(i): arc(("p", a, i), ("p", a, j), j == i - 1 or mutant == "jump")
        for b in range(a):
            for j in range(N + 1): arc(("p", a, i), ("p", b, j))
        for r in R: arc(r, ("p", a, i), opens(a, i, r[1]))
        for s in S: arc(s, ("p", a, i), a > 0 and i == N)
        arc("t", ("p", a, i), not (a == k - 1 and i >= N - 1))
        arc("u", ("p", a, i), a == k - 1 and mutant != "notrap")
    arc("t", "u")
    for r in R: arc("t", r); arc("u", r)
    for s in S: arc(s, "t"); arc("u", s)
    if len(S) == 2: arc("r*", "s*")
    for x, y in itertools.combinations(R, 2):
        if tr(y[1], x[1]): assert not tr(x[1], y[1]); x, y = y, x
        if tr(x[1], y[1]): arc(x, y, y[2] == x[2] - (y[1][0] == k + 1))
        else: arc(x, y, coin())
    for s in S:
        for r in R: arc(s, r, r[2] == J if (TT, r[1]) in trans else coin())
    for i in range(W):
        w = ("w", i)
        for j in range(i): arc(w, ("w", j), coin())
        op = {(a, g): coin() for a in range(k) for g in (0, 1, 2, "T")}
        beatsu = coin()
        if beatsu and mutant != "nouniform":
            c = coin()
            for g in (0, 1, 2, "T"): op[k - 1, g] = c
        arc(w, "u", beatsu)
        for _, a, p in P: arc(w, ("p", a, p), op[a, cl(p)])
        free = lambda e: not all(op[a, e[a]] for a in range(k))
        for r in R: arc(w, r, not free(r[1][1]) or coin())
        for s in S: arc(w, s, not free(TT) or coin())
        arc(w, "t", any(not op[a, top] for a in range(1, k)) and coin())
    return V, A
if __name__ == "__main__":
    k, N, J, W, seed = map(int, sys.argv[1:6]); V, A = build(k, N, J, W, seed, *sys.argv[6:7])
    print(len(V)); [print("".join(map(str, r))) for r in A]
