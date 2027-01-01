"""Exact suffix identities of the RT2-both late measure at point k (both constructions), from the engine's own lists:
full = (1,0); from row 2 = (cos 2t, -sin 2t) [sloping only]; from row 4 = (cos a, -sin a); from row 5 = (cos b, -sin b);
plus the length identity L = W and the mirror symmetry of the two lists."""
import math
from flint import arb
from mpmath import mp, mpf
import engine2 as E, rt2b_kraw as KM, rt2b_slope as KS
def lists(KR, kf):
    km = arb(kf); q = KR.derived(km, [arb(mp.nstr(v, 48)) for v in KR.point(mpf(kf))])
    pick = lambda k, n: q[n]
    atoms, bands = [], []
    for mir, sg in ((False, 1), (True, -1)):
        atoms.append((lambda k: arb(0), lambda k: q['p'], 'p0', (), mir))
        atoms.append((lambda k, sg=sg: sg*(E.PI + q['t']), lambda k: q['c']*q['A'], 'cA', (), mir))
        bands.append(((lambda k: q['t'] + q['a'], lambda k: q['t'] + q['b']) if sg == 1 else
                      (lambda k: -q['t'] - q['b'], lambda k: -q['t'] - q['a'])) + (lambda k: q['s'], 'b', mir))
    thr = {'L': [], 'R': []}
    L0, R0, _ = E.build(km, km, atoms, bands, arb(0), thr); down = -R0[-1].vec[1]
    L, R, W = E.build(km, km, atoms, bands, down/2, thr)
    return L, R, q
def suffix(lst, i):
    S = (arb(0), arb(0))
    for e in lst[i:]: S = (S[0] + e.vec[0], S[1] + e.vec[1])
    return S
worst = 0
for KR, ks in ((KM, ['0.497', '0.53', '0.57735', '0.6', '0.627']), (KS, ['0.46822', '0.48', '0.49', '0.4964'])):
    for kf in ks:
        L, R, q = lists(KR, kf); a, b, t = q['a'], q['b'], q['t']
        for lst in (L, R):
            ang = [e.mid_lo for e in lst]
            i4 = next(i for i, e in enumerate(lst) if e.kind == 'band' and abs(e.mid_lo - float(a.mid())) < 1e-9)
            i5 = next(i for i, e in enumerate(lst) if abs(e.mid_lo - math.pi/2) < 1e-12)
            res = [suffix(lst, 0)[0] - 1, suffix(lst, 0)[1], suffix(lst, i4)[0] - a.cos(), suffix(lst, i4)[1] + a.sin(),
                   suffix(lst, i5)[0] - b.cos(), suffix(lst, i5)[1] + b.sin(), q['L'] - q['W']]
            if KR is KS:
                res += [suffix(lst, 1)[0] - (2*t).cos(), suffix(lst, 1)[1] + (2*t).sin()]
            worst = max(worst, max(abs(float(x.mid())) for x in res))
        sym = max(abs(float((x.vec[c] - y.vec[c]).mid())) for x, y in zip(L[:-1], R[:-1]) for c in (0, 1))
        print(KR.__name__, kf, 'rows', len(L), 'L/R mirror diff %.1e' % sym)
print('worst identity residual %.1e' % worst)
