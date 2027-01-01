"""Claude: RT2 asymmetric branch, lower bound in pair 8 (t late on both lists) and escape of the path."""
import json, math, os, sys
from flint import arb, ctx
from mpmath import mpf
import engine2 as E2, rt2_asym as AS
ctx.prec = 160
def setup(k0, k1):
    kb, K = AS.krawczyk(k0, k1)
    if K is None: return None
    km = arb(str((mpf(k0)+mpf(k1))/2))
    zm = AS.point_solve(float(km.mid()))
    Km = [arb(str(v)) for v in zm]
    Cb, tb, Pb = AS.derived(kb, K); Cm, tm, Pm = AS.derived(km, Km)
    return kb, km, Cb, tb, Pb, Pm
def build(kb, km, Pb, Pm):
    sel = lambda nm: (lambda kk: Pm[nm] if kk is km else Pb[nm])
    atoms = [(lambda kk: arb(0), sel('p'), 'p'), (lambda kk: E2.PI + kk.atan(), lambda kk: (Pm if kk is km else Pb)['c']*(Pm if kk is km else Pb)['G'], 'aG')]
    bands = [(lambda kk: kk.atan() + sel('alp')(kk), lambda kk: kk.atan() + sel('bet')(kk), lambda kk: (Pm if kk is km else Pb)['s'], 'B')]
    tm, tbx = km.atan(), kb.atan()
    return E2.build(km, kb, atoms, bands, Pb['g'], {'L': [(tm, tbx)], 'R': [(tm, tbx)]})
def check_box(k0, k1):
    S = setup(k0, k1)
    if S is None: return 'krawczyk'
    kb, km, Cb, tests, Pb, Pm = S
    if not all(tests.values()): return 'tests ' + ','.join(n for n, v in tests.items() if not v)
    try: left, right, W = build(kb, km, Pb, Pm)
    except ValueError as ex: return f'build {ex}'
    t = km.atan()
    iL_aG = next(i for i, e in enumerate(left) if 'aG' in e.tags)
    skipL = lambda i, j, lst, hd: hd and i <= iL_aG and not (lst[i].kind == 'band' and False)
    # left: skip with-down starts at p (0), anywhere in the band, or at aG; but the full-band start (G+A, Y-g) is
    # certified separately below (strict), since the engine's partial box would include the tight end.
    iR_B = [i for i, e in enumerate(right) if any(tg.startswith('B') for tg in e.tags)]
    skipR = lambda i, j, lst, hd: hd and (i == 0 or i in iR_B)
    okL, iL, _ = E2.check(left, W, W, late_upto=t, skip_family=False, skip=skipL)
    if not okL: return f'left {iL}'
    okR, iR, _ = E2.check(right, W, W, late_upto=t, skip_family=False, skip=skipR)
    if not okR: return f'right {iR}'
    P = Pb; c, s, G, A, B, a, b, g, kk = P['c'], P['s'], P['G'], P['A'], P['B'], P['a'], P['b'], P['g'], kb
    Y = kk*(A - B) - (b - a); Z = -right[-1].vec[1]
    hand = {'(G+A)^2+(Y-g)^2<1': (G + A)**2 + (Y - g)**2 < 1, 'c+(bet-alp)/2<1': c + (P['bet'] - P['alp'])/2 < 1,
            'Z>0': Z > 0, 'Z<b': b - Z > 0,
            'without-down L: (G+A)^2+Y^2<1': (G + A)**2 + Y**2 < 1,
            'without-down R: (p+A)^2+(pk+b-a)^2<1': (P['p'] + A)**2 + (P['p']*kk + b - a)**2 < 1,
            'kA<pk': P['p']*kk - kk*A > 0}
    bad = [n for n, v in hand.items() if not v]
    return 'ok' if not bad else 'hand ' + ','.join(bad)
def identities(kf):
    kb = arb(repr(kf)); z = AS.point_solve(kf); K = [arb(str(v)) for v in z]
    C, tests, P = AS.derived(kb, K)
    left, right, W = build(kb, kb, P, P)
    Ssum = lambda lst, i: (sum((e.vec[0] for e in lst[i:]), arb(0)), sum((e.vec[1] for e in lst[i:]), arb(0)))
    iaG = next(i for i, e in enumerate(left) if 'aG' in e.tags)
    res = {'left full=(L,l)': (Ssum(left, 0)[0] - P['L'], Ssum(left, 0)[1] - P['l']),
           'left from aG=(G,-g)': (Ssum(left, iaG)[0] - P['G'], Ssum(left, iaG)[1] + P['g']),
           'right full=(L,-l)': (Ssum(right, 0)[0] - P['L'], Ssum(right, 0)[1] + P['l']),
           'W=C_k': (W - C, arb(0))}
    iB = [i for i, e in enumerate(right) if any(tg.startswith('B') for tg in e.tags)]
    res['right from band start=(A,-a)'] = (Ssum(right, iB[0])[0] - P['A'], Ssum(right, iB[0])[1] + P['a'])
    # last band piece of P-band ends at beta: sum from the Q-band start = (B,-b)
    iQ = [i for i, e in enumerate(right) if 'BP' in e.tags]
    if iQ: res['right from 2nd band=(B,-b)'] = (Ssum(right, iQ[0])[0] - P['B'], Ssum(right, iQ[0])[1] + P['b'])
    return max(max(abs(float(u.mid())), abs(float(v.mid()))) for u, v in res.values()), {n: '%.1e' % max(abs(float(u.mid())), abs(float(v.mid()))) for n, (u, v) in res.items()}
if __name__ == '__main__':
    for kf in [0.5203, 0.53, 0.545, 0.556, 0.563]:
        r, tags = identities(kf); print('identities', kf, '%.1e' % r, tags if kf == 0.53 else '')
    prog = 'rt2_asym_lower.json'; st = json.load(open(prog)) if os.path.exists(prog) else {}
    k = mpf('0.5203'); bx = []
    while k < mpf('0.564'): bx.append((k, min(k + mpf('0.0001'), mpf('0.564')))); k = bx[-1][1]
    def split(k0, k1, d=0):
        r = check_box(k0, k1)
        if r == 'ok' or d >= 7: return r if r == 'ok' else f'{r} @[{k0},{k1}]'
        mm = (k0+k1)/2; x = split(k0, mm, d+1)
        return x if x != 'ok' else split(mm, k1, d+1)
    for i, (a, b) in enumerate(bx):
        if str(i) in st: continue
        st[str(i)] = [str(a), str(b), split(a, b)]
        if i % 50 == 0: json.dump(st, open(prog, 'w')); print(f'{len(st)}/{len(bx)} fails={sum(v[2] != "ok" for v in st.values())}', flush=True)
    json.dump(st, open(prog, 'w'))
    bad = [v for v in st.values() if v[2] != 'ok']
    print('TOTAL', len(st), 'fails', len(bad), bad[:4])
