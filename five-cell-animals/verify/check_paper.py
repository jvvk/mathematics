"""Every tiling in paper/paper.tex, coded from the wording of the paper alone (not from the route files).
run_all.sh runs it as: python3 -I check_paper.py 150 5.
Each construction becomes a rule placed(centre) -> orientations; a cell is covered by looking at all 20 possible
centres, and must be covered exactly once. Usage: python3 -I check_paper.py [animals per case] [seed]"""

import random
import sys
from functools import reduce
from itertools import permutations
from math import gcd

N = int(sys.argv[1]) if len(sys.argv) > 1 else 60
rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
R = [
    lambda x, y: (x, y),
    lambda x, y: (-y, x),
    lambda x, y: (-x, -y),
    lambda x, y: (y, -x),
]


def nu(n):
    if n == 0:
        return 10**9
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


dig = lambda j, n: (n >> j) & 1


def npi(z):
    return nu(z[0] * z[0] + z[1] * z[1])


sub = lambda p, q: (p[0] - q[0], p[1] - q[1])


def covered_once(A, placed, B, cells=150, small=12):
    """A: list of cells; placed(c) = orientations o with R[o](A) + c in the tiling."""
    for t in range(cells):
        r = small if t % 2 else B
        g = (rnd.randint(-r, r), rnd.randint(-r, r))
        n = 0
        for o in range(4):
            for a in A:
                x, y = R[o](*a)
                n += o in placed((g[0] - x, g[1] - y))
        if n != 1:
            return False
    return True


# ---- Theorem 2(a): A = {0,d,u,v,w}
def line_a(P, mut=0):
    for d0, d1, u, v, w in permutations(P):
        if (d1 - d0) % 5:
            continue
        d, u, v, w = d1 - d0, u - d0, v - d0, w - d0
        h = (-(u + v + w)) % 5  # residues 0,1,2,3,4 sum to 0
        if (2 * w - h) % 5 == 0 and (u + v - h) % 5 == 0:
            break
    else:
        raise ValueError
    S = u + v
    A = [(a, 0) for a in (0, d, u, v, w)]
    if (u - v) % 2:
        j = nu(d) if d % 2 == 0 else nu(S - d)
        assert j >= 1
        j += mut
        X = lambda e: e % 2 == 0 and dig(j, e) == 0
        Xp = lambda e: e % 2 == 0 and dig(j, e) == 1

        def placed(c):
            r, e = (c[0] + c[1]) % 5, c[0] - c[1]
            o = []
            if r == 0:
                o += [0] * X(e) + [1] * X(e - S)
            if r == h:
                o += [3] * Xp(e) + [2] * Xp(e - S)
            return o

        return A, placed, "case1"
    if d % 2:

        def placed(c):
            return [0] * (c[0] % 5 == 0 and c[0] % 2 == mut) + [2] * (
                c[0] % 5 == h and c[0] % 2 == 1
            )

        return A, placed, "case2"
    s = nu(d) + mut
    k = S if u % 2 == 0 else 2 * w

    def placed(c):
        z, p = c[0] + c[1], c[0] % 2
        o = []
        if z % 5 == 0 and dig(s, z) == p:
            o.append(0 if p == 0 else 1)
        if z % 5 == h and dig(s, z - k) == 1 - p:
            o.append(3 if p == 0 else 2)
        return o

    return A, placed, "case3"


# ---- Theorem 2(b): A = {0,a,b,c,d}, residues r,r,s,s with r+s != 0
def signs(L, Rr, a_mod):
    """E[i][n], F[i][n] of Case 3, i mod 2L, n mod 2Rr."""
    I, T = 2 * L, 2 * Rr
    E = [[0] * T for _ in range(I)]
    if L == 2 or 4 <= Rr < L:
        m = 1 if L == 2 else (L - Rr) // 2
        q = [0] * L
        for t in range(1, L + 1):
            q[t % L] = -1 if t <= m else 1
        E[0] = [1 if n < Rr else -1 for n in range(T)]
        for i in range(I - 1):
            for n in range(T):
                src = (n + (q[i % L] == -1) - (q[(i + 1) % L] == 1)) % T
                E[i + 1][n] = -q[i % L] * E[i][src]
        Q = lambda i, n: q[i % L]
    else:
        steps = ["23"] * (1) if Rr == 2 else ["1"] * L + ["23"] * ((Rr - L) // 2)
        seq = "".join(steps)
        assert len(seq) == Rr
        e = [1 if i < L else -1 for i in range(I)]
        qs = []
        for n in range(T):
            for i in range(I):
                E[i][n] = e[i]
            c = seq[n % Rr]
            qs.append(-1 if c == "3" else 1)
            e = (
                [-e[i - 1] for i in range(I)]
                if c == "1"
                else (e if c == "2" else [-x for x in e])
            )
        Q = lambda i, n: qs[n % Rr]
    F = [
        [Q(i + 1, n + 1) * E[(i + 1) % I][(n + 1) % T] for n in range(T)]
        for i in range(I)
    ]
    return E, F


def line_b(P, mut=0):
    z0 = next(x for x in P if sum((y - x) % 5 == 0 for y in P) == 1)
    Q = [x - z0 for x in P if x != z0]
    a = Q[0]
    b = next(x for x in Q[1:] if (x - a) % 5 == 0)
    c, d = [x for x in Q if x not in (a, b)]
    if nu(b - a) > nu(d - c):
        a, b, c, d = c, d, a, b
    l, g = b - a, d - c
    s, t = nu(l), nu(g)
    A = [(x, 0) for x in (0, a, b, c, d)]
    if s == t:

        def placed(c0):
            return [0 if dig(s + mut, c0[0]) == 0 else 2] if c0[0] % 5 == 0 else []

        return A, placed, "equal"
    if s == 0:
        if a % 2:
            a, b, l = b, a, -l

        def placed(c0):
            z, p = c0[0] + c0[1], c0[0] % 2
            if z % 5:
                return []
            sg = 1 if p == dig(t, z) else -1
            th = 1 ^ dig(t, z) ^ dig(t, z + sg * l) ^ mut
            return [(0 if th else 1) if sg == 1 else (2 if th else 3)]

        return A, placed, "case1"
    j = nu(a - c)
    if j < s:
        M = 2 ** (j + 1)

        def placed(c0):
            z, p = c0[0] + c0[1], c0[0]
            if z % 5:
                return []
            D = dig(s, z) ^ dig(t + mut, z)
            q = p + a * D
            return [0 if D else 1] if dig(j, q) == dig(s, z) else [3 if D else 2]

        return A, placed, "case2"
    L = 2**s
    M = 2 * L
    Rr = 2 ** (t - s)
    if (c - a) % M:
        a, b, l = b, a, -l
    assert (a - c) % M == 0 == (a - d) % M and (b - a - L) % M == 0 and a % 2
    E, F = signs(L, Rr, a)
    if mut:
        F = F[1:] + F[:1]  # planted error: negative copies one position off
    inv = pow(a, -1, M)
    w = pow(l // L, -1, 2 * Rr)
    T = 2 * Rr

    def placed(c0):
        z = c0[0] + c0[1]
        if z % 5:
            return []
        i, n, o = c0[0] * inv % M, (z // L) * w % T, []
        # the positive copy that reaches i at time n: horizontal if E_i(n+1)=1 (centre i-1), else vertical (centre i)
        if E[i][n] == 1 and E[i][(n + 1) % T] == -1:
            o.append(1)
        k = (i + 1) % M
        if E[k][n] == 1 and E[k][(n + 1) % T] == 1:
            o.append(0)
        if F[i][n] == 1 and F[i][(n - 1) % T] == -1:
            o.append(3)
        k = (i - 1) % M
        if F[k][n] == 1 and F[k][(n - 1) % T] == 1:
            o.append(2)
        return o

    return A, placed, "case3 L%s R%s" % tuple("=%d" % x if x < 8 else ">=8" for x in (L, Rr))


def line_c(P, mut=0):
    z0 = next(x for x in P if sum((y - x) % 5 == 0 for y in P) == 1)
    Q = [x - z0 for x in P if x != z0]
    a = Q[0]
    b = next(x for x in Q[1:] if (x - a) % 5 == 0)
    k = 2 * nu(b - a) + mut

    def placed(c0):
        if (c0[0] + 2 * c0[1]) % 5:
            return []
        return [chi_pi(c0, k)]

    return [(x, 0) for x in [0] + Q], placed, "opposite"


def chi_pi(z, k):
    """A homomorphism-like colouring of all of Z[i]: divide by pi^k, rounding consistently on each coset of pi^k Z[i]."""
    x, y = z
    # coset representative of z modulo pi^k: peel the k lowest pi-adic digits (digit set {0,1}), then read digit k
    for _ in range(k):
        e = (x + y) % 2
        x -= e
        x, y = (x + y) // 2, (y - x) // 2
    return (x + y) % 2


# ---- planar rules with the pi-adic colouring (Prop. C and Prop. T are checked on the lattice pi^k Z[i] and its cosets)
def rand_line(kind):
    B = 10 ** rnd.choice([1, 2, 4, 9])
    while True:
        r = rnd.randint(1, 4)
        if kind == "a":
            res = rnd.sample(range(5), 4)
            res.append(res[0])
        else:
            s = rnd.choice(
                [x for x in range(1, 5) if x != r and (kind == "c" or (x + r) % 5)]
            )
            if kind == "c":
                s = 5 - r
            res = [0, r, r, s, s]
        k1, k2 = (2 ** rnd.randint(0, 6) for _ in range(2))
        P = [5 * rnd.randint(-B, B) + x for x in res]
        if kind == "a":
            m = rnd.choice([1, 2, 2, 4])
            P = [P[0] + 0] + [P[0] + (x - P[0]) for x in P[1:]]
            P[4] = P[0] + 5 * m * rnd.randint(1, B)
        else:
            P[2] = P[1] + 5 * k1 * rnd.choice([1, 3, -5, 7])
            P[4] = P[3] + 5 * k2 * rnd.choice([1, 3, -5, 7])
            if rnd.random() < 0.6 and kind == "b":
                P = [0] + [x if x % 2 else x + 5 for x in P[1:]]
                P[2] = P[1] + 5 * k1 * rnd.choice([1, 3, -5])
                P[4] = P[3] + 5 * k2 * rnd.choice([1, 3, -5])
                q = 5 * 2 * max(1, min(k1, k2))
                P[3] += next(
                    5 * t for t in range(q) if (P[3] + 5 * t - P[1]) % min(k1, k2) == 0
                )
                P[4] = P[3] + 5 * k2 * rnd.choice([1, 3, -5])
            if kind == "c":
                P[4] = P[3] + 5 * k1 * rnd.choice([1, 3, -5, 7])
        g = reduce(gcd, [x - P[0] for x in P])
        if len(set(P)) == 5 and g == 1:
            rnd.shuffle(P)
            return P, B


ok = True
for kind, rule in (("a", line_a), ("b", line_b), ("c", line_c)):
    seen, caught, muts = {}, 0, 0
    for _ in range(N * (6 if kind == "b" else 3)):
        P, B = rand_line(kind)
        A, pl, name = rule(P)
        good = covered_once(A, pl, 10 * B)
        seen.setdefault(name, [0, 0])[0 if good else 1] += 1
        ok &= good
        A, pl, _ = rule(P, 1)
        muts += 1
        caught += not covered_once(A, pl, 10 * B, 20000)
    ok &= caught == muts > 0
    print(
        "Theorem 2(%s)" % kind,
        {k: "pass %d fail %d" % tuple(v) for k, v in sorted(seen.items())},
        "altered rejected %d/%d" % (caught, muts),
        flush=True,
    )


# ---- sign arrays of Case 3: equations (sum), (diff), sign changes, for all L, R up to 32
def arrays(L, Rr):
    E, F = signs(L, Rr, 1)
    I, T = 2 * L, 2 * Rr
    for i in range(I):
        for n in range(T):
            if E[(i + L) % I][n] != -E[i][n] or E[i][(n + Rr) % T] != -E[i][n]:
                return False
            if F[(i + L) % I][n] != -F[i][n] or F[i][(n + Rr) % T] != -F[i][n]:
                return False
            e = lambda x: E[x % I][n]
            e1 = lambda x: E[x % I][(n + 1) % T]
            f = lambda x: F[x % I][n]
            f1 = lambda x: F[x % I][(n - 1) % T]
            h = lambda x: e(x) == e1(x)
            k = lambda x: f(x) == f1(x)
            if h(i + 1) - h(i) + k(i - 1) - k(i):
                return False
            if (
                e(i)
                - e1(i)
                + e(i + 1)
                + e1(i + 1)
                + f(i)
                - f1(i)
                + f(i - 1)
                + f1(i - 1)
            ):
                return False
    return True


res = {(2**i, 2**j): arrays(2**i, 2**j) for i in range(1, 6) for j in range(1, 6)}
ok &= all(res.values())
print("sign arrays L,R in 2..32:", sum(res.values()), "of", len(res), "pass")
print("PASS" if ok else "FAIL")
# ==== Plane: Theorem 8 with Lemmas 6 and 7, Propositions 9, 10, 11 ====
det = lambda p, q: p[0]*q[1]-p[1]*q[0]
add = lambda p, q: (p[0]+q[0], p[1]+q[1])
mul = lambda k, p: (k*p[0], k*p[1])
J = lambda p: (-p[1], p[0])
def hnf(gens):
    """gens: [(vector, value tuple, moduli)]; row-reduce, carrying a homomorphism. Returns basis rows with values, or None if inconsistent."""
    mods = gens[0][2]; rows = [(v, tuple(val)) for v, val, _ in gens]
    comb = lambda r, s, k: (sub(r[0], mul(k, s[0])), tuple((x-k*y) % m for x, y, m in zip(r[1], s[1], mods)))
    out = []
    for col in (0, 1):
        act = [r for r in rows if r[0][col] != 0]; rest = [r for r in rows if r[0][col] == 0]
        while len(act) > 1:
            act.sort(key=lambda r: abs(r[0][col])); p = act[0]; new = [comb(r, p, r[0][col]//p[0][col]) for r in act[1:]]
            rest += [r for r in new if r[0][col] == 0]; act = [p]+[r for r in new if r[0][col] != 0]
        if not act:
            return None                                     # rank below two
        out.append(act[0]); rows = rest
    if any(any(r[1]) for r in rows): return None
    return out, mods
def value(H, z):
    """(coset representative of z, value of z minus representative)"""
    (b1, b2), mods = H; k1 = z[0]//b1[0][0]; z = sub(z, mul(k1, b1[0])); k2 = z[1]//b2[0][1]; z = sub(z, mul(k2, b2[0]))
    return z, tuple((k1*x+k2*y) % m for x, y, m in zip(b1[1], b2[1], mods))
def generic(P):
    for p, q, u, v, w in permutations(P):
        if det(sub(q, p), sub(v, u)) == 0 or det(sub(q, p), sub(add(u, v), mul(2, w))) == 0:
            return False
    return True


def in_basis(P):
    """coordinates of the cells in a basis of G(A), first cell at 0"""
    V = [sub(p, P[0]) for p in P]; H = hnf([(v, (0,), (1,)) for v in V[1:] if v != (0, 0)])
    (b1, _), (b2, _) = H[0]; Dt = det(b1, b2)
    return [(det(v, b2)//Dt, det(b1, v)//Dt) for v in V]
def two_colour(B, C, f, flip=0):
    """Lemma 4 literally: returns a rule on Z^2 (0 = B, 2 = C)"""
    lab = lambda x: (f[0]*x[0]+f[1]*x[1]) % 5; gens = []
    for r in range(5):
        S = [(b, 0) for b in B if lab(b) == r]+[(c, 1) for c in C if lab(c) == r]
        assert len(S) == 2
        dl = sub(S[0][0], S[1][0]); chi = int(S[0][1] == S[1][1])
        if dl != (0, 0): gens.append((dl, ((chi+flip) % 2,), (2,)))
        else: assert chi == 0
    H = hnf(gens)
    if H is None: return None
    return lambda c: [value(H, c)[1][0]] if lab(c) == 0 else []
def cover_sets(sets, placed, B, cells=100):
    for t in range(cells):
        r = 12 if t % 2 else B; g = (rnd.randint(-r, r), rnd.randint(-r, r))
        if sum(o in placed(sub(g, a)) for o, S in enumerate(sets) for a in S) != 1: return False
    return True
FORMS = [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]
def pattern(P):
    c = {}
    for x, y in P: c[x % 5, y % 5] = c.get((x % 5, y % 5), 0)+1
    m = sorted(c.values(), reverse=True)
    if m == [3, 1, 1]: return 'T'
    if m == [2, 1, 1, 1]:
        q = max(c, key=c.get); o = [k for k in c if k != q]
        if all((sum(k[i] for k in o)-3*q[i]) % 5 == 0 for i in (0, 1)): return 'C'
    return ''.join(map(str, m))
def main_rule(P, flip=0):
    """Theorem 8 for cells given in a basis of G: returns (sets, rule)"""
    neg = lambda S, w=(0, 0): [sub(w, a) for a in S]
    for f in FORMS:
        lab = [(f[0]*x+f[1]*y) % 5 for x, y in P]; cnt = sorted((lab.count(r) for r in set(lab)), reverse=True)
        if cnt == [1]*5: return [P, []], (lambda c, f=f: [0] if (f[0]*c[0]+f[1]*c[1]) % 5 == 0 else [])
    for f in FORMS:
        lab = [(f[0]*x+f[1]*y) % 5 for x, y in P]; cnt = sorted((lab.count(r) for r in set(lab)), reverse=True)
        if cnt == [2, 1, 1, 1]:
            p = next(l for l in lab if lab.count(l) == 2); h = (-sum(set(lab))) % 5
            w = next(P[i] for i in range(5) if (2*lab[i]-p-h) % 5 == 0); w2 = mul(2, w)
            o = P[lab.index(p)]; B = [sub(a, o) for a in P]; C = [sub(sub(w2, a), o) for a in P]   # centre row moved to 0
            C = [a for a in C]; r = two_colour(B, C, f, flip)
            if r: return [B, C], lambda c, r=r: r(c)
        if cnt == [2, 2, 1] and sum(lab) % 5:
            o = next(P[i] for i in range(5) if lab.count(lab[i]) == 1); B = [sub(a, o) for a in P]; r = two_colour(B, neg(B), f, flip)
            if r: return [B, neg(B)], lambda c, r=r: r(c)
    return None
def rand_cells(kind, B):
    if kind == 'any': return [(rnd.randint(-B, B), rnd.randint(-B, B)) for _ in range(5)]
    while True:
        o, a, b = [(rnd.randrange(5), rnd.randrange(5)) for _ in range(3)]
        if det(sub(a, o), sub(b, o)) % 5: break
    res = [o, o, o, a, b] if kind == 'T' else [o, o, a, b, sub(sub(mul(3, o), a), b)]
    return [(x+5*rnd.randint(-B, B), y+5*rnd.randint(-B, B)) for x, y in res]
seen = {}; caught = tot = 0
for _ in range(4*N):
    B = 10**rnd.choice([1, 2, 6]); P = rand_cells("any", B)
    if not generic(P):
        continue
    P = in_basis(P); k = pattern(P)
    if k in 'TC': continue
    r = main_rule(P); good = bool(r) and cover_sets(r[0], r[1], 10*B); seen.setdefault(k, [0, 0])[0 if good else 1] += 1; ok &= good
    q = main_rule(P, 1)
    if q and r[0][1]: tot += 1; caught += not cover_sets(q[0], q[1], 10*B)
ok &= caught == tot > 0
print('Theorem 8', {k: 'pass %d fail %d' % tuple(v) for k, v in sorted(seen.items())}, 'altered rejected %d/%d' % (caught, tot), flush=True)
def prop9(P, mut=0):
    """cells in a basis of G, first three the triple"""
    u, v, b = sub(P[1], P[0]), sub(P[2], P[0]), sub(P[3], P[0]); d = sub(P[4], P[3])
    H = hnf([(u, (1, 0), (3, 2)), (v, (2, 0), (3, 2)), (d, (0, 1), (3, 2))])
    if H is None: return None
    f = next(m for m in ((i, j) for i in range(5) for j in range(5)) if all((m[0]*x[0]+m[1]*x[1]-t) % 5 == 0 for x, t in ((u, 0), (v, 0), (d, 0), (b, 1))))
    tab = {0: {(0, 0): 0, (0, 1): 1}, 2: {(1, 0): 1, (2, 1): 1}, -2: {(1, 0): 0, (2, 1): 0}}
    if mut: tab[2] = {(1, 0): 1, (1, 1): 1}
    def placed(c):
        i = (f[0]*c[0]+f[1]*c[1]+2) % 5-2
        if i not in tab: return []
        s = tab[i].get(value(H, sub(c, mul(i, b)))[1]); return [] if s is None else [s]
    A = [sub(p, P[0]) for p in P]; return [A, [mul(-1, a) for a in A]], placed
def presrv(z): return (z[0]*z[0]+z[1]*z[1]) % 5 == 0
def kern(z): return next(f for f in FORMS if (f[0]*z[0]+f[1]*z[1]) % 5 == 0)
def prop10(P, mut=0):
    """cells in Z^2, first two the double point"""
    d = sub(P[1], P[0])
    for u, v, w in permutations(P[2:]):
        if presrv(sub(u, v)) and npi(sub(u, v)) == npi(d): S1, S2, z, nm = w, w, sub(u, v), 'a'
        elif presrv(sub(v, w)) and det(J(sub(u, v)), sub(u, w)) % 5 == 0 and npi(sub(u, v)) == npi(sub(u, w)) == npi(d): S1, S2, z, nm = w, v, sub(u, v), 'b'
        else: continue
        f = kern(z); k = npi(d)+mut; B = [sub(a, S1) for a in P]; C = [J(sub(a, S2)) for a in P]
        return [B, C], (lambda c: [chi_pi(c, k)] if (f[0]*c[0]+f[1]*c[1]) % 5 == 0 else []), nm
    return None
def prop11(P, mut=0):
    """cells in Z^2, first three the triple"""
    for o, U, V in permutations(P[:3]):
        for C, W in (P[3:], P[:2:-1]):
            U1, V1, C1, W1 = (sub(x, o) for x in (U, V, C, W)); k = npi(U1); E = sub(W1, mul(2, C1)); D = add(add(U1, V1), E)
            if not (npi(V1) > k and npi(E) == k and det(V1, D)): continue
            for m in (2, -2):
                f = lambda z: (z[0]+m*z[1]) % 5
                if f(C1) == 0 or (f(W1)-2*f(C1)) % 5: continue
                H = hnf([(V1, (1,), (2,)), (D, (1,), (2,))]); HJ = hnf([(J(V1), (1,), (2,)), (J(D), (1,), (2,))])
                B = [sub(a, C1) for a in ((0, 0), U1, V1, C1, W1)]
                # alpha: reduction modulo pi^(k+1), extended coset by coset; beta, beta': one step along V, D (JV, JD)
                def placed(c):
                    if f(c): return []
                    a = chi_pi(c, k+mut); b = value(HJ if a else H, c)[1][0]
                    return [2*b+a]
                return [B, [J(a) for a in B], [mul(-1, a) for a in B], [mul(-1, J(a)) for a in B]], placed
    return None
for name, kind, rule in (('Proposition 9', 'T', prop9), ('Proposition 10', 'C', prop10), ('Proposition 11', 'T', prop11)):
    seen, tried, caught, tot = {}, 0, 0, 0
    while sum(map(sum, seen.values())) < 3*N:
        B = 10**rnd.choice([1, 2, 6]); P = rand_cells(kind, B); tried += 1
        if len(set(P)) < 5 or not generic(P): continue
        Q = in_basis(P) if rule is prop9 else P; r = rule(Q)
        if r is None: continue
        nm = r[2] if len(r) > 2 else 'all'; good = cover_sets(r[0], r[1], 10*B); seen.setdefault(nm, [0, 0])[0 if good else 1] += 1; ok &= good
        q = rule(Q, 1); tot += 1; caught += not (cover_sets(q[0], q[1], 10*B) and cover_sets(q[0], q[1], 10*B, 5000))
    ok &= caught == tot > 0
    print(name, {k: 'pass %d fail %d' % tuple(v) for k, v in sorted(seen.items())}, 'altered rejected %d/%d' % (caught, tot), 'hypotheses hold in %.3f of samples' % (3*N/tried), flush=True)
print('ALL PASS' if ok else 'SOME FAIL')
sys.exit(0 if ok else 1)
