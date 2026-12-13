"""Claude's general q-series lift for PROOF8 Sections 4-5 at p = 19 (pivot y_8 = q, Z_8 = 1). 2026-12-12.
System: beta_k = b_k / q^(r-k)_+ by the exact scaled recursion; y_k = 1 on J, q Z_k off J.
A(z) = sum A_i beta_i q^(i-r)_+ z^(i-8);  G(z) = (20-q) A(z) - (20 - q z) z^11 A(1)  (root equation, mu eliminated).
E = -1 + sum A_i beta_i q^(r-i)_+  (= f(1)/19).  All series have coefficients in GF(19^N) = residues of W(F)[[q]].
Contradiction: first nonzero coefficient of E at order n < 19 - r (then v(E) = n t < 1)."""
from math import comb
from itertools import product
import flint
from p8engine import A
P = 19
class S:
    """truncated power series over an fq_default field"""
    def __init__(s, F, m, c=None):
        s.F, s.m = F, m; c = list(c or []); s.c = (c + [F(0)] * m)[:m]
    def __add__(s, o): o = s._c(o); return S(s.F, s.m, [a + b for a, b in zip(s.c, o.c)])
    __radd__ = __add__
    def __neg__(s): return S(s.F, s.m, [-a for a in s.c])
    def __sub__(s, o): return s + (-s._c(o))
    def __rsub__(s, o): return s._c(o) - s
    def _c(s, o):
        if isinstance(o, S): return o
        return S(s.F, s.m, [s.F(o % P) if isinstance(o, int) else o])
    def __mul__(s, o):
        if not isinstance(o, S):
            o = s.F(o % P) if isinstance(o, int) else o; return S(s.F, s.m, [a * o for a in s.c])
        r = [s.F(0)] * s.m
        for i, a in enumerate(s.c):
            if a == 0: continue
            for j in range(s.m - i):
                if o.c[j] != 0: r[i + j] += a * o.c[j]
        return S(s.F, s.m, r)
    __rmul__ = __mul__
    def __pow__(s, n):
        r = S(s.F, s.m, [s.F(1)])
        for _ in range(n): r = r * s
        return r
    def sh(s, k): return S(s.F, s.m, [s.F(0)] * k + s.c[:s.m - k]) if k >= 0 else S(s.F, s.m, s.c[-k:])
    def inv(s):
        a0 = s.c[0]; r = [s.F(0)] * s.m; r[0] = a0 ** -1
        for n in range(1, s.m): r[n] = -r[0] * sum((s.c[k] * r[n - k] for k in range(1, n + 1)), s.F(0))
        return S(s.F, s.m, r)
    def first(s): return next((i for i, a in enumerate(s.c) if a != 0), None)

QSER = {}
def system(F, m, J, r, Z):
    """Z: dict k -> S (ratio y_k/q) for off-J k, missing = exact 0; returns beta dict, q.
    q is the series variable unless QSER['q'] is set (changed parameter)."""
    one = S(F, m, [F(1)]); zero = S(F, m); q = QSER.get("q") or one.sh(1)
    beta = {20: one, 19: -one}
    for k in range(18, 7, -1):
        tot = zero
        for j in range(k + 1, 21):
            c = comb(20 - k, j - k)
            if k in J: term = beta[j] * q ** (max(0, r - j) - max(0, r - k))
            else:
                Zk = Z.get(k)
                if Zk is None: continue
                term = beta[j] * Zk ** (j - k) * q ** (max(0, r - j) - max(0, r - k) + j - k)
            tot = tot - term * c
        beta[k] = tot
    return beta, q
def Aofz(F, m, beta, q, r, w):
    tot = S(F, m)
    for i in range(8, 19): tot = tot + A[i] * beta[i] * q ** max(0, i - r) * w ** (i - 8)
    return tot
def Gof(F, m, J, r, Z, w):
    beta, q = system(F, m, J, r, Z)
    assert q is not None
    A1 = Aofz(F, m, beta, q, r, S(F, m, [F(1)])); Aw = Aofz(F, m, beta, q, r, w)
    return (S(F, m, [F(20)]) - q) * Aw - (S(F, m, [F(20)]) - q * w) * w ** 11 * A1
def Gquot(F, m, J, r, Z, w):
    """G(z)/(z-1) evaluated at w (G(1) = 0 identically), by synthetic division of the z-polynomial"""
    beta, q = system(F, m, J, r, Z); one = S(F, m, [F(1)])
    alpha = [A[i] * beta[i] * q ** max(0, i - r) for i in range(8, 19)]
    A1 = sum(alpha, S(F, m))
    g = [(S(F, m, [F(20)]) - q) * a for a in alpha] + [S(F, m)] * 2
    g[11] = g[11] - A1 * 20; g[12] = g[12] + q * A1
    # synthetic division by (z - 1): quotient coefficients
    deg = 12; quo = [S(F, m)] * deg; acc = S(F, m)
    for e in range(deg, 0, -1):
        acc = acc + g[e]; quo[e - 1] = acc
    assert all(x == 0 for x in (acc + g[0]).c), "G(1) != 0"
    tot = S(F, m); wp = one
    for c in quo: tot = tot + c * wp; wp = wp * w
    return tot
def Eof(F, m, J, r, Z):
    beta, q = system(F, m, J, r, Z)
    tot = S(F, m, [F(-1 % P)])
    for i in range(8, 19): tot = tot + A[i] * beta[i] * q ** max(0, r - i)
    return tot

def lift_classes(F, m, J, r, classes):
    """classes: list of (indices, residue, kind) kind in {'pivot','simple','pdouble'} ('pdouble': other root at a
    double residue 1 shared with the pivot: solve G(z)/(z-1) = 0). Newton coefficient by coefficient."""
    coef = [[res] + [F(0)] * (m - 1) for idx, res, kind in classes]
    def build():
        Z = {}
        for (idx, res, kind), c in zip(classes, coef):
            for i in idx: Z[i] = S(F, m, c)
        return Z
    unk = [n for n, (idx, res, kind) in enumerate(classes) if kind != "pivot"]
    def eqs(Z):
        out = []
        for n in unk:
            idx, res, kind = classes[n]; w = Z[idx[0]]
            out.append(Gquot(F, m, J, r, Z, w) if kind == "pdouble" else Gof(F, m, J, r, Z, w))
        return out
    e0 = eqs(build())
    if any(g.c[0] != 0 for g in e0): return None, "residue not a root"
    for lev in range(1, m):
        Z = build(); base = [g.c[lev] for g in eqs(Z)]
        cols = []
        for n in unk:
            coef[n][lev] += F(1); cols.append([g.c[lev] - b for g, b in zip(eqs(build()), base)]); coef[n][lev] -= F(1)
        k = len(unk)
        M = [[cols[j][i] for j in range(k)] + [-base[i]] for i in range(k)]
        for c in range(k):
            p = next((i for i in range(c, k) if M[i][c] != 0), None)
            if p is None: return None, f"singular Jacobian at order {lev}"
            M[c], M[p] = M[p], M[c]; iv = M[c][c] ** -1; M[c] = [x * iv for x in M[c]]
            for i in range(k):
                if i != c and M[i][c] != 0:
                    f = M[i][c]; M[i] = [x - f * y for x, y in zip(M[i], M[c])]
        for j, n in enumerate(unk): coef[n][lev] += M[j][k]
    Z = build()
    for g in eqs(Z): assert all(x == 0 for x in g.c), "lift residual"
    return Z, None


def lift_param(F, m, J, r, classes, pk):
    """Changed parameter: class pk has Z = res + X exactly (X the series variable); q becomes an unknown series
    with q(0) = 0. Unknowns: all non-pivot classes except pk, and q. Equations: G = 0 at every non-pivot class."""
    coef = [[res] + [F(0)] * (m - 1) for idx, res, kind in classes]
    qc = [F(0)] * m
    def build():
        Z = {}
        for n, ((idx, res, kind), c) in enumerate(zip(classes, coef)):
            cc = list(c)
            if n == pk: cc = [res, F(1)] + [F(0)] * (m - 2)
            for i in idx: Z[i] = S(F, m, cc)
        QSER["q"] = S(F, m, qc)
        return Z
    eqcls = [n for n, (idx, res, kind) in enumerate(classes) if kind != "pivot"]
    unk = [("z", n) for n in eqcls if n != pk] + [("q", None)]
    def eqs():
        Z = build(); out = []
        for n in eqcls:
            idx, res, kind = classes[n]; w = Z[idx[0]]
            out.append(Gquot(F, m, J, r, Z, w) if kind == "pdouble" else Gof(F, m, J, r, Z, w))
        return out
    def bump(u_, lev, val):
        if u_[0] == "q": qc[lev] += val
        else: coef[u_[1]][lev] += val
    try:
        e0 = eqs()
        if any(g.c[0] != 0 for g in e0): return None, None, "residue not a root"
        for lev in range(1, m):
            base = [g.c[lev] for g in eqs()]; cols = []
            for u_ in unk:
                bump(u_, lev, F(1)); cols.append([g.c[lev] - b for g, b in zip(eqs(), base)]); bump(u_, lev, -F(1))
            k = len(unk); assert k == len(base)
            M = [[cols[j][i] for j in range(k)] + [-base[i]] for i in range(k)]
            for c in range(k):
                p = next((i for i in range(c, k) if M[i][c] != 0), None)
                if p is None: return None, None, f"singular Jacobian (param) at order {lev}"
                M[c], M[p] = M[p], M[c]; iv = M[c][c] ** -1; M[c] = [x * iv for x in M[c]]
                for i in range(k):
                    if i != c and M[i][c] != 0:
                        f = M[i][c]; M[i] = [x - f * y for x, y in zip(M[i], M[c])]
            for j, u_ in enumerate(unk): bump(u_, lev, M[j][k])
        for g in eqs(): assert all(x == 0 for x in g.c), "param lift residual"
        Z = build(); qs = QSER["q"]
        return Z, qs, None
    finally:
        pass

def Gsmall1(F, m, J, r, Z, k8=8):
    """G(W1)/W1 for W1 = Z[8] (small root, y_8 = q W1, pivot elsewhere), cancelling W1 through
    beta_8 = W1 * gamma, gamma = -sum_j C(12, j-8) beta_j q^(max(0,r-j) - (r-8) + (j-8)) W1^(j-9)."""
    beta, q = system(F, m, J, r, Z); W = Z[8]; one = S(F, m, [F(1)])
    gam = S(F, m)
    for j in range(9, 21):
        gam = gam - comb(12, j - 8) * beta[j] * q ** (max(0, r - j) - (r - 8) + (j - 8)) * W ** (j - 9)
    # check consistency beta_8 = W gamma
    assert all(x == 0 for x in (beta[8] - W * gam).c), "beta_8 != W gamma"
    alpha = [A[i] * beta[i] * q ** max(0, i - r) for i in range(8, 19)]
    A1 = sum(alpha, S(F, m))
    inner = A[8] * gam
    for e in range(1, 11): inner = inner + alpha[e] * W ** (e - 1)
    return (S(F, m, [F(20)]) - q) * inner - (S(F, m, [F(20)]) - q * W) * W ** 10 * A1
def Gquot_w(F, m, J, r, Z, w):
    """G(z)/(z - W1) at w, W1 = Z[8]"""
    beta, q = system(F, m, J, r, Z); W = Z[8]; one = S(F, m, [F(1)])
    alpha = [A[i] * beta[i] * q ** max(0, i - r) for i in range(8, 19)]
    A1 = sum(alpha, S(F, m))
    g = [(S(F, m, [F(20)]) - q) * a for a in alpha] + [S(F, m)] * 2
    g[11] = g[11] - A1 * 20; g[12] = g[12] + q * A1
    quo = [S(F, m)] * 12; acc = S(F, m)
    for e in range(12, 0, -1):
        acc = g[e] + W * acc if e < 12 else g[e]; quo[e - 1] = acc
    rem = g[0] + W * acc
    tot = S(F, m); wp = one
    for c in quo: tot = tot + c * wp; wp = wp * w
    return tot, rem
def lift_later(F, m, J, r, classes, pk):
    """classes kinds: 'pivot' (Z=1, contains 9), 'small1' (contains 8), 'small2', 'simple'; class pk: Z = res + X."""
    coef = [[res] + [F(0)] * (m - 1) for idx, res, kind in classes]
    qc = [F(0)] * m
    def build():
        Z = {}
        for n, ((idx, res, kind), c) in enumerate(zip(classes, coef)):
            cc = [res, F(1)] + [F(0)] * (m - 2) if n == pk else list(c)
            for i in idx: Z[i] = S(F, m, cc)
        QSER["q"] = S(F, m, qc); return Z
    eqcls = [n for n, c in enumerate(classes) if c[2] != "pivot"]
    unk = [("z", n) for n in eqcls if n != pk] + [("q", None)]
    def eqs():
        Z = build(); out = []
        for n in eqcls:
            idx, res, kind = classes[n]; w = Z[idx[0]]
            if kind == "small1": out.append(Gsmall1(F, m, J, r, Z))
            elif kind == "small2": out.append(Gquot_w(F, m, J, r, Z, w)[0])
            else: out.append(Gof(F, m, J, r, Z, w))
        return out
    def bump(u_, lev, val):
        if u_[0] == "q": qc[lev] += val
        else: coef[u_[1]][lev] += val
    if any(g.c[0] != 0 for g in eqs()): return None, None, "residue not a root"
    for lev in range(1, m):
        base = [g.c[lev] for g in eqs()]; cols = []
        for u_ in unk:
            bump(u_, lev, F(1)); cols.append([g.c[lev] - b for g, b in zip(eqs(), base)]); bump(u_, lev, -F(1))
        k = len(unk)
        M = [[cols[j][i] for j in range(k)] + [-base[i]] for i in range(k)]
        for c in range(k):
            p = next((i for i in range(c, k) if M[i][c] != 0), None)
            if p is None: return None, None, f"singular Jacobian (later) at order {lev}"
            M[c], M[p] = M[p], M[c]; iv = M[c][c] ** -1; M[c] = [x * iv for x in M[c]]
            for i in range(k):
                if i != c and M[i][c] != 0:
                    f = M[i][c]; M[i] = [x - f * y for x, y in zip(M[i], M[c])]
        for j, u_ in enumerate(unk): bump(u_, lev, M[j][k])
    for g in eqs(): assert all(x == 0 for x in g.c), "later lift residual"
    Z = build()
    # G(W1) itself must vanish and the W2 remainder must be G(W1) = 0
    return Z, QSER["q"], None
