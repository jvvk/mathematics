"""PROOF8 Section 7, d = t at 19: the nine exceptional tuples with x10 != 0 do not lift.
Built from the definitions of PROOF8 §3/§5 (not from Codex's series.py). Work in F19[[q]] mod q^K, K = 7, since 19 = unit*q^7.
Witnesses: y_k = q Z_k off J = {12,13,15,16,17}; centroid 1 on J. Residue classes are simple roots of zH, so equal residues mean
equal witnesses, residue 0 means exactly zero, residue 1 means Z = Z8 = 1 exactly. One unknown series per other residue class.
Equations: G(Z) = (20-q)A(Z) - (20-qZ) Z^11 A(1) at each unknown class; E = -1 + sum A_i beta_i q^(12-i)_+.
Default: solve G = 0 for the unknowns, then E must vanish through degree K-1. If the G-Jacobian is singular mod 19, swap one
G-equation for E/q (valid since E = 0 and E(0) = 19E = O(q^7)) and test the dropped G-equation instead. Claude 2026-12-12."""
from math import comb
import sympy as sp
p, K = 19, 7
J = {12, 13, 15, 16, 17}
Ai = {i: comb(20, i) // 19 % p for i in range(8, 19)}
class S:
    def __init__(s, c): s.c = [x % p for x in (list(c) + [0] * K)[:K]]
    def __add__(s, o): o = o if isinstance(o, S) else S([o]); return S([a + b for a, b in zip(s.c, o.c)])
    __radd__ = __add__
    def __neg__(s): return S([-a for a in s.c])
    def __sub__(s, o): return s + (-(o if isinstance(o, S) else S([o])))
    def __rsub__(s, o): return S([o]) - s
    def __mul__(s, o):
        o = o if isinstance(o, S) else S([o]); r = [0] * K
        for i, a in enumerate(s.c):
            if a:
                for j in range(K - i): r[i + j] += a * o.c[j]
        return S(r)
    __rmul__ = __mul__
    def __pow__(s, n):
        r = S([1])
        for _ in range(n): r = r * s
        return r
Q = S([0, 1])
def qp(n): return Q ** n
def model(Z):
    """Z: dict k -> S (scaled witness) for k off J in 8..18. Returns G as a function and E."""
    b = {20: S([1]), 19: S([-1])}
    for k in range(18, 7, -1):
        tot = S([0])
        for i in range(k + 1, 21):
            w = S([1]) if k in J else (Z[k] ** (i - k)) * qp(max(0, i - 12) - max(0, k - 12))
            tot = tot + comb(20 - k, i - k) * b[i] * w
        b[k] = -tot
    def A(z): return sum((Ai[i] * b[i] * qp(max(0, i - 12)) * z ** (i - 8) for i in range(8, 19)), S([0]))
    A1 = A(S([1]))
    def G(z): return (20 - Q) * A(z) - (20 - Q * z) * z ** 11 * A1
    E = -1 + sum((Ai[i] * b[i] * qp(max(0, 12 - i)) for i in range(8, 19)), S([0]))
    return G, E
def run(tup, swap=None):
    x9, x10, x11, s = tup
    res = {8: 1, 9: x9, 10: x10, 11: x11, 14: (x11 + s) % p, 18: (x11 + 3 * s) % p}
    cls = sorted({r for r in res.values() if r not in (0, 1)})
    def build(vals):
        Z = {k: (S([0]) if r == 0 else S([1]) if r == 1 else vals[cls.index(r)]) for k, r in res.items()}
        G, E = model(Z)
        eqs = [G(vals[i]) for i in range(len(cls))]
        Eq = S(E.c[1:])                      # E/q, used only when swapping
        return eqs, E, Eq
    def system(vals):
        eqs, E, Eq = build(vals)
        if swap is None: return eqs, [E]
        test = eqs[swap]; eqs = eqs[:swap] + eqs[swap + 1:] + [Eq]
        return eqs, [test, E]
    vals = [S([r]) for r in cls]; n = len(cls)
    f0, _ = system(vals)
    assert all(e.c[0] == 0 for e in f0), (tup, "constants")
    Jm = sp.zeros(n, n)                      # reduced Jacobian by differences of the constant terms: exact, equations are polynomial
    for j in range(n):
        for h in range(1, p):                # derivative mod 19 via finite differences over F19 would need interpolation; use symbolic instead
            break
    zsym = sp.symbols(f"u0:{n}")
    # symbolic constant-term evaluation: rebuild at q = 0 with sympy symbols
    def const_eqs(sy):
        class C:  # constant-term model: q = 0, so only q^0 terms survive; reuse model through S with sympy-friendly arithmetic is awkward, so do it directly
            pass
        b = {20: sp.Integer(1), 19: sp.Integer(-1)}
        Zs = {k: (0 if r == 0 else 1 if r == 1 else sy[cls.index(r)]) for k, r in res.items()}
        for k in range(18, 7, -1):
            b[k] = -sum(comb(20 - k, i - k) * b[i] * (1 if k in J else (Zs[k] ** (i - k) if max(0, i - 12) - max(0, k - 12) == 0 else 0)) for i in range(k + 1, 21))
        Af = lambda z: sum(Ai[i] * b[i] * (1 if i <= 12 else 0) * z ** (i - 8) for i in range(8, 19))
        G = lambda z: sp.expand(20 * Af(z) - 20 * z ** 11 * Af(1))
        E1 = None
        eqs = [G(sy[i]) for i in range(n)]
        return eqs
    ce = const_eqs(zsym)
    if swap is not None:
        # E/q constant term = coefficient of q^1 in E: take symbolic derivative in q via the S model at a generic point is heavy;
        # instead compute its gradient numerically from the S model by exact difference over residues lifted as polynomials in a dummy
        pass
    sub = {zsym[i]: cls[i] for i in range(n)}
    rows = [[int(sp.diff(e, zsym[j]).subs(sub)) % p for j in range(n)] for e in ce]
    if swap is not None:
        rows = rows[:swap] + rows[swap + 1:]
        # gradient of (E/q) constant term: difference the S model in each unknown with a step of 1 in the constant term is not linear;
        # use the fact that this term is a polynomial of degree <= 12 in each variable and recover the derivative by Lagrange over F19
        def eq_const(v):
            vv = [S([x]) for x in v]; _, _, Eq = build(vv); return Eq.c[0]
        base = list(cls); grad = []            # the q^1 coefficient of E is linear in the constant terms, so one exact difference is the derivative
        for j in range(n):
            v = list(base); v[j] += 1
            grad.append((eq_const(v) - eq_const(base)) % p)
        quad = [(eq_const([x + (2 if i == j else 0) for i, x in enumerate(base)]) - 2 * eq_const([x + (1 if i == j else 0) for i, x in enumerate(base)]) + eq_const(base)) % p for j in range(n)]
        assert not any(quad), "E/q constant term is not linear"
        rows.append(grad)
    Jm = sp.Matrix(rows); det = int(Jm.det()) % p
    if det == 0: return None, "singular"
    Ji = Jm.inv_mod(p)
    for _ in range(K + 1):
        f, _ = system(vals)
        for d in range(K):
            pass
        corr = [sum(int(Ji[i, j]) * f[j] for j in range(n)) if False else None for i in range(n)]
        newv = []
        for i in range(n):
            c = S([0])
            for j in range(n): c = c + int(Ji[i, j]) * f[j]
            newv.append(vals[i] - c)
        vals = newv
    f, tests = system(vals)
    assert all(not any(e.c) for e in f), (tup, "Newton did not converge")
    return det, [next((d for d, c in enumerate(t.c) if c), None) for t in tests], [[c for c in t.c] for t in tests]
T = [(0, 7, 1, 6), (0, 13, 0, 5), (0, 13, 0, 13), (0, 14, 0, 1), (0, 14, 0, 14), (10, 1, 0, 1), (11, 11, 11, 3), (11, 11, 11, 9), (18, 1, 17, 1)]
for tup in T:
    out = run(tup)
    if out[1] == "singular":
        print(tup, "G-Jacobian singular; swapping")
        for sw in range(len({r for r in [tup[0], tup[1], tup[2], (tup[2] + tup[3]) % p, (tup[2] + 3 * tup[3]) % p] if r not in (0, 1)})):
            o = run(tup, sw)
            print("   swap", sw, "->", "singular" if o[1] == "singular" else f"det {o[0]}, first nonzero degree of dropped G: {o[1][0]}, of E: {o[1][1]}; dropped G series {o[2][0]}")
    else:
        print(tup, "det", out[0], "first nonzero degree of E:", out[1][0], "E series:", out[2][0])
