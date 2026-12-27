"""Checks the hand-derived formulas of Section 3 (Theorem 1, Lemma 6) of box-search.tex and the explicit six-column
strategy, end to end in exact arithmetic, against the brute-force game evaluation of construct_agl.py."""
import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")
import sys, pathlib
from fractions import Fraction as F
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from construct_agl import agl, columns, column_payoffs, value

def shown(m, a, b):
    """formulas as printed in box-search.tex (Lemma 6 and the strategy of Theorem 1)."""
    c = F(m - 2, 3)
    ind_C = F(m - 1, 6 * m) * ((2 * m - 1) * a + (2 * m + 2) * b)
    mid_C = (a + b) * F(m - 1, 2)
    if m % 2:
        th = lambda a, b: F(m + 1) * (a + b) / (3 * ((m + 1) * a + (m - 1) * b))
    else:
        th = lambda a, b: ((m * m + 2) * a + (m * m - 4) * b) / (3 * m * (m * a + (m - 2) * b))
    D = (m - 1) * (a * a + b * b) + 2 * m * a * b
    E = (m * m - 1) * (a * a + b * b) + 2 * (m * m - m + 1) * a * b
    lam = ((m + 1) * (a * a + b * b) + 2 * (m - 2) * a * b) / ((m + 1) * D)
    mu = ((m - 2) * (m + 1) * a * a + 6 * (m * m - m + 1) * a * b + (5 * m - 4) * (m + 1) * b * b) / (6 * E)
    tC, tD = th(a, b), th(b, a)
    W = {'A': lam * (1 - mu), 'B': lam * mu, 'C': (1 - lam) * (1 - mu) * tC, 'Cr': (1 - lam) * (1 - mu) * (1 - tC),
         'D': (1 - lam) * mu * tD, 'Dr': (1 - lam) * mu * (1 - tD)}
    def rev(a, b):  # matched-pair value of (PQ)^m with the reversed coupling
        return ((m - 1) ** 2 * a + (m * m - 1) * b) / F(4 * m) if m % 2 else ((m - 2) * a + m * b) / F(4)
    g = {  # (gPP, gQQ, gM) per column, Lemma 6
        'A': (c * a + m * b, c * b, F(m - 1, 2) * b), 'B': (c * a, c * b + m * a, F(m - 1, 2) * a),
        'C': (c * a + (c + 1) * b, c * b + c * a, mid_C), 'Cr': (c * a + (c + 1) * b, c * b + c * a, rev(a, b)),
        'D': (c * a + c * b, c * b + (c + 1) * a, mid_C), 'Dr': (c * a + c * b, c * b + (c + 1) * a, rev(b, a))}
    ind = {'A': F(m - 1, 2) * b, 'B': F(m - 1, 2) * a, 'C': ind_C, 'Cr': ind_C,
           'D': F(m - 1, 6 * m) * ((2 * m - 1) * b + (2 * m + 2) * a)}
    ind['Dr'] = ind['D']
    return W, g, ind, (tC, tD)

ok = True
for m in [2, 3, 4, 5, 7, 8, 9, 11, 13]:
    fam = agl(m); cols = columns(m)
    for a, b in [(1, 1), (1000, 1), (1, 997), (3, 7), (22, 5)]:
        a, b = F(a), F(b); TB = m * (a + b)
        W, g, ind, th = shown(m, a, b)
        assert all(w > 0 for w in W.values()) and sum(W.values()) == 1 and all(0 < t < 1 for t in th)
        pay = {k: column_payoffs(w, pi, fam, m, a, b) for k, (w, pi) in cols.items()}
        for k in cols:
            G = lambda H: TB - pay[k][H]
            gPP, gQQ, gM = g[k]
            gU = (m * ind[k] - gM) / (m - 1)
            P = [(0, 1), (0, m - 1)]; Q = [(m, m + 1), (m, 2 * m - 1)]
            assert all(G(H) == gPP for H in P), (m, k, 'PP')
            assert all(G(H) == gQQ for H in Q), (m, k, 'QQ')
            assert all(G((i, m + i)) == gM for i in range(m)), (m, k, 'M')
            assert all(G((i, m + j)) == gU for i in range(m) for j in range(m) if i != j), (m, k, 'U')
        target = value(m, a, b)
        bad = [H for H in pay['A'] if sum(W[k] * pay[k][H] for k in W) != target]
        ok &= not bad
        print(f'm={m} a:b={a}:{b} closed forms OK, explicit 6-column strategy {"OK" if not bad else "FAIL"}', flush=True)
print('ALL OK' if ok else 'FAILED')
raise SystemExit(0 if ok else 1)
