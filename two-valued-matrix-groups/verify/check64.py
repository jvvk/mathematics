"""Check of the n = 64 counterexample from its formulas: VU = 16 I, the 96 vectors, the 64 columns, and the orbit bound 96.
Exact integers. `python check64.py` runs the checks; `python check64.py mutants` plants errors and expects each to fail; `gap` writes gens.g, the input of lowindex.g."""
import itertools, random, sys
import numpy as np
X = list(itertools.product((0, 1), repeat=4)); ix = {x: i for i, x in enumerate(X)}
add = lambda x, y: tuple((p + q) % 2 for p, q in zip(x, y))
Q = lambda x: (x[0]*x[1] + x[2]*x[3]) % 2
br = lambda x, y: (x[0]*y[1] + x[1]*y[0] + x[2]*y[3] + x[3]*y[2]) % 2
def perm_op(f):                       # (g h)(x) = h(f(x))
    M = np.zeros((16, 16), int)
    for x in X: M[ix[x], ix[f(x)]] = 1
    return M
T = lambda z: perm_op(lambda x: add(x, z))
Mz = lambda z: np.diag([(-1)**br(z, x) for x in X])
Dg = np.diag([(-1)**Q(x) for x in X])
F4 = np.array([[(-1)**br(x, y) for y in X] for x in X])          # 4F
def transvection(t): return lambda x: add(x, t) if br(x, t) else x   # generates Sp(4,2); an involution
units = [tuple(int(i == j) for j in range(4)) for i in range(4)]
# all generators scaled by 4 so everything stays integral
GENS = [4*T(z) for z in units] + [4*Mz(z) for z in units] + [4*perm_op(transvection(t)) for t in X if any(t)] + [4*Dg, F4]
R = []
for z in X:
    for s in (1, -1):
        R += [tuple(s*4*int(x == z) for x in X), tuple(s*(-1)**br(z, x) for x in X), tuple(s*(-1)**((Q(x)+br(z, x)) % 2) for x in X)]
Rset = set(R)
def UV(mut=None):
    e = lambda f: np.array([(-1)**(f(*x) % 2) for x in X])
    u = [np.array([4*int(x == (0,)*4) for x in X]), e(lambda a,b,c,d: a*b+c*d), e(lambda a,b,c,d: a*b+c*d), e(lambda a,b,c,d: a*b+c*d+a)]
    v = [e(lambda a,b,c,d: a*b+a*d+b*c), e(lambda a,b,c,d: a*b+a*c+b*c+b*d), e(lambda a,b,c,d: a*b+a*d+b*c+b*d+a+1), e(lambda a,b,c,d: a*c+a*d+b*c+c*d+b)]
    if mut == "sign": v[2] = -v[2]
    if mut == "quad": v[1] = e(lambda a,b,c,d: a*b+a*c+b*d)
    if mut == "entry": v[0][5] *= -1
    if mut == "seed": u[3] = u[2]
    U, V = [], []
    for i in range(4):
        for p, q, r, s in X:
            B = lambda h: np.array([(-1)**(s*x[3]) * h[ix[add(x, (p, q, 0, r))]] for x in X])
            U.append(B(u[i])); V.append(B(v[i]))
    return np.array(U), np.array(V).T
def check(mut=None):
    out = {}
    U, V = UV(mut); I = np.eye(16, dtype=int)
    out["R has 96 vectors spanning"] = len(Rset) == 96 and np.linalg.matrix_rank(np.array(R)) == 16
    out["generators orthogonal"] = all((g @ g.T == 16*I).all() for g in GENS)
    out["generators permute R"] = all(all((w % 4 == 0).all() and tuple(w//4) in Rset for w in (g @ np.array(R).T).T) for g in GENS)
    out["VU = 16 I"] = (V @ U == 16*I).all()
    out["rows of U in R"] = all(tuple(row) in Rset for row in U)
    out["R.V = +-4"] = set(np.abs(np.array(R) @ V).ravel()) == {4}
    # direct: random words, entries of rho = U g V / 16 and the product rule
    rng = random.Random(1); ok = True; prev = None
    for _ in range(300):
        g = 4*I
        for _ in range(12): g = g @ rng.choice(GENS); ok &= (g % 4 == 0).all(); g = g // 4
        A = U @ g @ V                                  # = 64 rho(g)
        ok &= set(np.unique(A)) == {-16, 16}
        if prev is not None: ok &= (prev[1] @ A == 64*(U @ ((prev[0] @ g)//4) @ V)).all()
        prev = (g, A)
    out["300 random elements: entries +-1/4, products"] = bool(ok)
    E = U @ V; out["identity idempotent, rank 16"] = (E @ E == 16*E).all() and np.trace(E) == 256
    return out
def orbits():
    """H/{+-1} = W = F_2^8, w = (u,v). A stabiliser avoiding -I meets H in a subspace L on which q(u,v) = [u,v] vanishes.
    Lower bound for the orbit of a moved point: |orbit of L| * 512 / |L|."""
    enc = lambda u, v: ix[u]*16 + ix[v]; W = [(u, v) for u in X for v in X]
    q = {enc(u, v): br(u, v) for u, v in W}; plus = lambda s, t: s ^ t
    assert all(enc(add(u, a), add(v, b)) == enc(u, v) ^ enc(a, b) for u, v in W for a, b in random.Random(2).sample(W, 9))
    # action read off from the actual matrices by conjugation, not from the paper's formulas
    lab = {}
    for u, v in W:
        m = T(u) @ Mz(v); lab[m.tobytes()] = lab[(-m).tobytes()] = enc(u, v)
    acts = []
    for g in GENS:
        a = []
        for u, v in W:
            c = g @ (T(u) @ Mz(v)) @ g.T; assert (c % 16 == 0).all(); a.append(lab[(c//16).tobytes()])
        acts.append(a)
    level = {frozenset([0])}; res = {}
    for d in range(5):
        seen, sizes = set(), []
        for L in level:
            if L in seen: continue
            orb, st = {L}, [L]
            while st:
                M = st.pop()
                for a in acts:
                    N = frozenset(a[w] for w in M)
                    if N not in orb: orb.add(N); st.append(N)
            seen |= orb; sizes.append(len(orb))
        res[d] = (len(level), sorted(sizes), min(sizes)*512//2**d)
        level = {L | {w ^ x for x in L} for L in level for w in range(256) if w not in L and all(q[w ^ x] == 0 for x in L)}
        level = {frozenset(L) for L in level}
    res["5 count"] = len(level); return res
if __name__ == "__main__":
    if sys.argv[1:] == ["mutants"]:
        for m in ("sign", "quad", "entry", "seed"):
            bad = [k for k, v in check(m).items() if not v]; print(m, "REJECTED by" if bad else "SURVIVED", bad)
    elif sys.argv[1:] == ["gap"]:
        rl = sorted(Rset); pos = {r: i+1 for i, r in enumerate(rl)}
        P = [[pos[tuple(w//4)] for w in (g @ np.array(rl).T).T] for g in GENS]
        z = [pos[tuple(-t for t in r)] for r in rl]
        print("gens:=List(%s,PermList);; z:=PermList(%s);;" % (P, z))
    else:
        for k, v in check().items(): print("OK  " if v else "FAIL", k)
        for k, v in orbits().items(): print("dim", k, v)
