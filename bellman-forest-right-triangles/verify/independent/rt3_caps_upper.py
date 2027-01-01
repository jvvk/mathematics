"""Claude: RT3 caps.md upper extension [.627, .66156] (both).
(1) late-both lower bound and escape: the RT2-both main certificates (rt2b_lower with EARLY = False, rt2b_escape);
(2) early orders: high.md's remaining-orders array with cap3.json masses (DATA), f in [0, .18432] (f = tan of the
    smaller early infimum, left by mirroring); for larger f the f = .18432 array (z = 0 there, checked), and with z = 0
    the interval set is unchanged; bound B(k) = .95139 + .39 (k - .662) instead of E;
(3) E < B(k) on the range."""
from boxes import ball
import json, os, sys
from itertools import product
from flint import arb, ctx
from mpmath import mpf
import engine2 as E
import rt3_high_lower as HL, rt2b_lower as LM, rt2b_escape as EM, rt2b_kraw as KR
ctx.prec = 160
CJ = json.load(open('../certificates/RT3/cap3.json'))
Bk = lambda k: arb('0.95139') + arb('0.39')*(k - arb('0.662'))
def corner(kk, ff): return CJ.get(f'{kk},{ff}')
def early_box(K0, F0, a, b, k0, k1, f0, f1):
    V = [[corner(K0 + i*a, F0 + j*b) for j in range(2)] for i in range(2)]
    k = ball(k0, k1); f = ball(f0, f1)
    lam = (k*10**6 - K0)/a; mu = (f*10**6 - F0)/b
    ms = [arb(V[0][0][n]) + lam*(V[1][0][n] - V[0][0][n]) + mu*(V[0][1][n] - V[0][0][n])
          + lam*mu*(V[1][1][n] - V[1][0][n] - V[0][1][n] + V[0][0][n]) for n in range(6)]
    if any(m < 0 for m in ms): return 'neg'
    L, Rl, M = HL.remaining_lists(k, f, *ms)
    for side, lst in (('L', L), ('R', Rl)):
        ok, why, _ = E.check(lst, M, Bk(k), skip_family=False)
        if not ok: return f'{side} {why}'
    return 'ok'
def leaves():
    out = []
    def rec(K, F, a, b):
        kids = [(K + i*a//2, F + j*b//2, a//2, b//2) for i, j in product(range(2), repeat=2)]
        if all(corner(kk[0] + i*kk[2], kk[1] + j*kk[3]) is not None for kk in kids for i in range(2) for j in range(2)):
            [rec(*kk) for kk in kids]
        else: out.append((K, F, a, b))
    rec(627000, 0, 34560, 184320)
    return out
def adapt(fn, k0, k1, f0, f1, d=0, maxd=10):
    r = fn(k0, k1, f0, f1)
    if r == 'ok': return 1, []
    if d >= maxd: return 0, [(float(k0), float(k1), float(f0), float(f1), r)]
    km, fm = (k0+k1)/2, (f0+f1)/2; n, bad = 0, []
    for A in ((k0, km), (km, k1)):
        for B in ((f0, fm), (fm, f1)):
            x, y = adapt(fn, A[0], A[1], B[0], B[1], d+1, maxd); n += x; bad += y
    return n, bad
def kadapt(fn, a, b, w, maxd=10):
    n, bad, k = 0, [], a
    while k < b:
        k1 = min(k + w, b); st = [(k, k1, 0)]
        while st:
            x0, x1, dd = st.pop(); r = fn(x0, x1)
            if r == 'ok': n += 1
            elif dd < maxd: st += [(x0, (x0+x1)/2, dd+1), ((x0+x1)/2, x1, dd+1)]
            else: bad.append((float(x0), float(x1), r))
        k = k1
    return n, bad
if __name__ == '__main__':
    prog = 'rt3_caps_upper.json'; st = json.load(open(prog)) if os.path.exists(prog) else {}
    lo, hi = mpf('0.627'), mpf('0.66156')
    if 'E<B' not in st:
        def eb(k0, k1):
            kb, K = KR.krawczyk(k0, k1)
            return 'ok' if K is not None and KR.derived(kb, K)['L'] < Bk(kb) else 'fail'
        st['E<B'] = kadapt(eb, lo, hi, mpf('0.0005')); json.dump(st, open(prog, 'w')); print('E<B', st['E<B'], flush=True)
    if 'z=0 at f=.18432' not in st:
        st['z=0 at f=.18432'] = all(v[2] == 0 for kk, v in CJ.items() if kk.endswith(',184320')); json.dump(st, open(prog, 'w'))
    if 'late' not in st:
        LM.EARLY = False
        st['late'] = kadapt(LM.lower_box, lo, hi, mpf('0.0001')); json.dump(st, open(prog, 'w')); print('late', st['late'][0], st['late'][1][:2], flush=True)
    if 'escape' not in st:
        st['escape'] = kadapt(EM.check_box, lo, hi, mpf('0.0001')); json.dump(st, open(prog, 'w')); print('escape', st['escape'][0], st['escape'][1][:2], flush=True)
    lv = leaves(); print('cap3.json leaves', len(lv), flush=True)
    for (K, F, a, b) in lv:
        key = f'early {K},{F},{a},{b}'
        if key in st: continue
        n, bad = adapt(lambda k0, k1, f0, f1: early_box(K, F, a, b, k0, k1, f0, f1),
                       mpf(K)/10**6, mpf(K + a)/10**6, mpf(F)/10**6, mpf(F + b)/10**6)
        st[key] = [n, bad]; json.dump(st, open(prog, 'w')); print(key, n, bad[:1], flush=True)
    # repair: a depth-10 box that failed is subdivided further (up to 4 more levels); the leaf passes when every
    # sub-box passes. Masses are homogeneous, so a failure there is interval dependency (point margins > 2.5e-4).
    for (K, F, a, b) in lv:
        key = f'early {K},{F},{a},{b}'
        if st[key][1] and not any(len(x) > 5 for x in st[key][1]):
            fn = lambda k0, k1, f0, f1, K=K, F=F, a=a, b=b: early_box(K, F, a, b, k0, k1, f0, f1)
            n_add, still = 0, []
            for (k0, k1, f0, f1, why) in st[key][1]:
                x, y = adapt(fn, mpf(k0), mpf(k1), mpf(f0), mpf(f1), 0, 4); n_add += x; still += y
            st[key] = [st[key][0] + n_add, [list(y) + ['after repair'] for y in still]]
            json.dump(st, open(prog, 'w')); print(key, 'repair: +', n_add, 'still', len(still), flush=True)
    # f beyond .18432: the f = .18432 boundary array, k-boxes, f fixed at .18432
    if 'beyond' not in st:
        tops = [(K, F, a, b) for (K, F, a, b) in lv if F + b == 184320]
        n, bad = 0, []
        for (K, F, a, b) in tops:
            x, y = adapt(lambda k0, k1, f0, f1: early_box(K, F, a, b, k0, k1, mpf('0.18432'), mpf('0.18432')),
                         mpf(K)/10**6, mpf(K + a)/10**6, mpf('0.18432'), mpf('0.18432'))
            n += x; bad += y
        st['beyond'] = [n, bad]; json.dump(st, open(prog, 'w'))
    ev = [v for kk, v in st.items() if kk.startswith('early')]
    print('TOTAL E<B', st['E<B'][0], 'late', st['late'][0], 'escape', st['escape'][0], 'early leaves', len(ev), 'boxes',
          sum(v[0] for v in ev), 'beyond', st['beyond'][0], 'z=0', st['z=0 at f=.18432'],
          'fails', len(st['E<B'][1]) + len(st['late'][1]) + len(st['escape'][1]) + sum(len(v[1]) for v in ev) + len(st['beyond'][1]))
