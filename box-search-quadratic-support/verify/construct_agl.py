"""Exact construction + end-to-end check of the AGL(1,m) Searcher strategy (k = 2, p = q = m, m a prime power).

Strategy: draw a column (word w, coupling pi in {id, rev}) with weight x, and an affine map s in AGL(1, F_m) uniformly.
P-box i (i in F_m) gets P-rank rk(s(i)); Q-box j gets Q-rank pi(rk(s(j))), where rk is a fixed bijection F_m -> {0..m-1}.
The searcher opens the boxes in the order w, the r-th P of w being the P-box of P-rank r.
Check: for every pair H of boxes, E[total time to find both] = t(B) - e3/e2 (Lidbetter's value), exactly."""
import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")
from fractions import Fraction as F
from itertools import combinations, product
import sys

# ---------- finite fields F_m for prime powers (small) ----------
def field(m):
    for p in range(2, m + 1):
        if all(p % d for d in range(2, p)):
            e, q = 0, 1
            while q < m: q *= p; e += 1
            if q == m: break
    else: raise ValueError
    if e == 1:
        return list(range(m)), (lambda x, y: (x + y) % m), (lambda x, y: (x * y) % m)
    # find an irreducible monic polynomial of degree e over F_p by brute force
    def polymulmod(u, v, mod):
        r = [0] * (2 * e - 1)
        for i, ui in enumerate(u):
            for j, vj in enumerate(v): r[i + j] = (r[i + j] + ui * vj) % p
        for d in range(2 * e - 2, e - 1, -1):
            c = r[d]
            if c:
                for k in range(e + 1): r[d - e + k] = (r[d - e + k] - c * mod[k]) % p
        return tuple(r[:e])
    elems = list(product(range(p), repeat=e))
    for tail in product(range(p), repeat=e):
        mod = list(tail) + [1]
        one = tuple([1] + [0] * (e - 1)); zero = tuple([0] * e)
        ok = all(polymulmod(u, v, mod) != zero for u in elems if u != zero for v in elems if v != zero)
        if ok: break
    idx = {u: i for i, u in enumerate(elems)}
    add = lambda x, y: idx[tuple((a + b) % p for a, b in zip(elems[x], elems[y]))]
    mul = lambda x, y: idx[polymulmod(elems[x], elems[y], mod)]
    return list(range(m)), add, mul

def agl(m):
    els, add, mul = field(m)
    return [tuple(add(mul(u, x), c) for x in els) for u in els if u != 0 for c in els]

def labels_shift(m):  # mutant: cyclic shifts only (not 2-transitive)
    return [tuple((x + c) % m for x in range(m)) for c in range(m)]
def labels_affine_mod(m):  # mutant for composite m: x -> ux + c mod m, u a unit
    from math import gcd
    return [tuple((u * x + c) % m for x in range(m)) for u in range(1, m) if gcd(u, m) == 1 for c in range(m)]

# ---------- game ----------
def boxes(m, a, b): return [('P', i, a) for i in range(m)] + [('Q', j, b) for j in range(m)]

def order(w, pi, s, m):
    """sequence of box indices (0..m-1 P, m..2m-1 Q)."""
    Pbox = [None] * m; Qbox = [None] * m
    for i in range(m): Pbox[s[i]] = i; Qbox[pi[s[i]]] = m + i
    rp = rq = 0; seq = []
    for c in w:
        if c == 'P': seq.append(Pbox[rp]); rp += 1
        else: seq.append(Qbox[rq]); rq += 1
    return seq

def column_payoffs(w, pi, fam, m, a, b):
    """exact E[time to find both targets] for every pair H, averaging over the label family."""
    t = [a] * m + [b] * m
    acc = {H: F(0) for H in combinations(range(2 * m), 2)}
    for s in fam:
        seq = order(w, pi, s, m); fin = {}; cum = 0
        for x in seq: cum += t[x]; fin[x] = cum
        for H in acc: acc[H] += max(fin[H[0]], fin[H[1]])
    return {H: v / len(fam) for H, v in acc.items()}

def value(m, a, b):
    t = [a] * m + [b] * m
    e2 = sum(x * y for x, y in combinations(t, 2)); e3 = sum(x * y * z for x, y, z in combinations(t, 3))
    return sum(t) - F(e3) / e2

def columns(m):
    I = tuple(range(m)); R = I[::-1]
    return {'A': ('P' * m + 'Q' * m, I), 'B': ('Q' * m + 'P' * m, I), 'C': ('PQ' * m, I), 'Cr': ('PQ' * m, R),
            'D': ('QP' * m, I), 'Dr': ('QP' * m, R)}

def weights(m, a, b, fam):
    """closed-form route: mix C/Cr and D/Dr so matched = unmatched, then barycentric in a triangle."""
    cols = columns(m); pay = {k: column_payoffs(w, pi, fam, m, a, b) for k, (w, pi) in cols.items()}
    TB = (a + b) * m
    # g-values = TB - payoff ; representative pairs
    P0, P1, Q0, Q1 = 0, 1, m, m + 1
    def g(k, H): return TB - pay[k][H]
    def gM(k): return g(k, (0, m))      # P-box 0 with Q-box 0: matched (phi = identity on F_m)
    def gU(k): return g(k, (0, m + 1))  # unmatched
    pts = {}
    for c, cr in (('C', 'Cr'), ('D', 'Dr')):
        # lam*gM(c)+(1-lam)gM(cr) = lam*gU(c)+(1-lam)gU(cr)
        d1 = gM(c) - gU(c); d0 = gM(cr) - gU(cr)
        lam = -d0 / (d1 - d0); assert 0 <= lam <= 1, (c, lam)
        pts[c] = ([(c, lam), (cr, 1 - lam)], (lam * g(c, (P0, P1)) + (1 - lam) * g(cr, (P0, P1)),
                                              lam * g(c, (Q0, Q1)) + (1 - lam) * g(cr, (Q0, Q1))))
    for k in ('A', 'B'): pts[k] = ([(k, F(1))], (g(k, (P0, P1)), g(k, (Q0, Q1))))
    V = TB - value(m, a, b); T = (V, V)
    for tri in combinations(['A', 'C', 'D', 'B'], 3):
        (x1, y1), (x2, y2), (x3, y3) = (pts[k][1] for k in tri)
        det = (x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1)
        if det == 0: continue
        l2 = ((T[0] - x1) * (y3 - y1) - (x3 - x1) * (T[1] - y1)) / det
        l3 = ((x2 - x1) * (T[1] - y1) - (T[0] - x1) * (y2 - y1)) / det
        l1 = 1 - l2 - l3
        if min(l1, l2, l3) >= 0:
            W = {}
            for lk, k in zip((l1, l2, l3), tri):
                for col, mu in pts[k][0]: W[col] = W.get(col, 0) + lk * mu
            return {k: v for k, v in W.items() if v}, pay
    return None, pay

def check(m, a, b, fam):
    W, pay = weights(m, a, b, fam)
    if W is None: return False, 'no triangle'
    target = value(m, a, b)
    bad = [H for H in pay['A'] if sum(W[k] * pay[k][H] for k in W) != target]
    return (not bad), (len(W), len(fam), W if bad == [] else bad[:3])

if __name__ == '__main__':
    ratios = [(1, 1), (1000, 1), (1, 997), (3, 7), (22, 5)]
    ok = True
    for m in [2, 3, 4, 5, 7, 8, 9]:
        fam = agl(m)
        for a, b in ratios:
            res, info = check(m, F(a), F(b), fam)
            ok &= res
            print(f"m={m} a/b={a}/{b} {'OK' if res else 'FAIL'} columns={info[0] if res else info} support<={info[0]*info[1] if res else '-'}", flush=True)
    print('ALL OK' if ok else 'SOME FAILED')
    raise SystemExit(0 if ok else 1)
