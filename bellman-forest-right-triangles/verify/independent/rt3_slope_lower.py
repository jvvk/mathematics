"""Claude: RT3 slope.md first branch, lower bound with t late on both lists (masses p at 0, cG at pi+t, density s on
t+[alpha, beta], left down g), plus the strict tests of the construction. Reuses rt2_asym_lower.build (same measure).
Tight families by hand: left full (L,l); from the band start (C,-S) = (L,l) - p(1,r), unit since p = 2s sin(t+lam)
(identity: |(L,l) - p(1,r)|^2 - 1 = p(p - 2s sin(t+lam))/s^2); inside the band convexity (c + (bet-alp)/2 < 1);
from (G,0): (G,-g). Right full (L,-l); from the bands (A,-a), (cos v,-sin v), (B,-b), then componentwise decrease."""
import json, os, sys
from flint import arb, ctx
from mpmath import mpf, mp
import engine2 as E2, rt3_slope_first as SF
from rt2_asym_lower import build
ctx.prec = 160
def tests(P, kb):
    t, lam, dl, gam, alp, bet = P['t'], P['lam'], P['delta'], P['gam'], P['alp'], P['bet']
    T = {'0<lam': lam > 0, 'lam<t': lam < t, 't<delta': dl > t, 'delta<pi/2-t': dl < E2.PI/2 - t,
         'pi/2-t<gam': gam > E2.PI/2 - t, 'gam<alp': gam < alp, 'alp<bet': alp < bet, 'bet<pi/2': bet < E2.PI/2,
         'gam+alp+t>pi': gam + alp + t > E2.PI, 'd>0': P['d'] > 0, 'x>0': P['x'] > 0, 'H>0': P['H'] > 0,
         'y>0': P['y'] > 0, 'm>0': P['m'] > 0, 'n>0': P['n'] > 0, 'D>0': P['D'] > 0, 'cosines>0': bool(P['L'] > 0 and P['A'] > 0 and P['B'] > 0 and P['G'] > 0 and P['l'] > 0 and P['a'] > 0 and P['b'] > 0 and P['g'] > 0)}
    return T
SIGN_D = True
def check_box(k0, k1):
    kb, K = SF.krawczyk(k0, k1)
    if K is None: return 'krawczyk'
    kmf = (mpf(k0) + mpf(k1))/2; km = arb(str(kmf))
    Pb = SF.derived(kb, K); Pm = SF.derived(km, [arb(mp.nstr(v, 48)) for v in SF.point(kmf)])
    T = tests(Pb, kb)
    if not SIGN_D: T.pop('d>0')
    bad = [n for n, v in T.items() if not v]
    if bad: return 'tests ' + ','.join(bad)
    # rt2_asym_lower.build needs P['c'], P['G'], P['p'], P['alp'], P['bet'], P['s'], P['g']
    try: left, right, W = build(kb, km, Pb, Pm)
    except ValueError as ex: return f'build {ex}'
    if not (W - Pb['E']).contains(0) and abs(float((W - Pb['E']).mid())) > 1e-30: return 'W != E'
    iL_aG = next(i for i, e in enumerate(left) if 'aG' in e.tags)
    skipL = lambda i, j, lst, hd: hd and i <= iL_aG
    iR_B = [i for i, e in enumerate(right) if any(tg.startswith('B') for tg in e.tags)]
    iR_p = next(i for i, e in enumerate(right) if e.tags == {'p'})
    skipR = lambda i, j, lst, hd: hd and (i == 0 or i == iR_p or i in iR_B)   # i == iR_p: hand test 'right omit first'
    t = km.atan()
    okL, iL, _ = E2.check(left, W, W, late_upto=t, skip_family=False, skip=skipL)
    if not okL: return f'left {iL}'
    okR, iR, _ = E2.check(right, W, W, late_upto=t, skip_family=False, skip=skipR)
    if not okR: return f'right {iR}'
    P = Pb; c, G, A, B, a, b, g, k = P['c'], P['G'], P['A'], P['B'], P['a'], P['b'], P['g'], kb
    Y = k*(A - B) - (b - a); Z = -right[-1].vec[1]
    hand = {'c+(bet-alp)/2<1': c + (P['bet'] - P['alp'])/2 < 1, 'Z>0': Z > 0, 'Z<b': b - Z > 0,
            'right omit first (p+A)^2+(kp-a)^2<1': (P['p'] + A)**2 + (k*P['p'] - a)**2 < 1,
            'without-down L: (G+A)^2+Y^2<1': (G + A)**2 + Y**2 < 1,
            'without-down R: (p+A)^2+(pk+b-a)^2<1': (P['p'] + A)**2 + (P['p']*k + b - a)**2 < 1, 'p>A': P['p'] > A,
            'E<.869': P['E'] < arb('0.869')}
    bad = [n for n, v in hand.items() if not v]
    return 'ok' if not bad else 'hand ' + ','.join(bad)
def identities(kf):
    kb = arb(kf); P = SF.derived(kb, [arb(mp.nstr(v, 48)) for v in SF.point(kf)])
    left, right, W = build(kb, kb, P, P)
    Ssum = lambda lst, i: (sum((e.vec[0] for e in lst[i:]), arb(0)), sum((e.vec[1] for e in lst[i:]), arb(0)))
    iaG = next(i for i, e in enumerate(left) if 'aG' in e.tags)
    iBL = next(i for i, e in enumerate(left) if e.kind == 'band')
    iB = [i for i, e in enumerate(right) if any(tg.startswith('B') for tg in e.tags)]
    C, S = P['delta'].cos(), P['delta'].sin()
    res = {'L full': (Ssum(left, 0)[0] - P['L'], Ssum(left, 0)[1] - P['l']),
           'L from band = (C,-S)': (Ssum(left, iBL)[0] - C, Ssum(left, iBL)[1] + S),
           'L from aG': (Ssum(left, iaG)[0] - P['G'], Ssum(left, iaG)[1] + P['g']),
           'R full': (Ssum(right, 0)[0] - P['L'], Ssum(right, 0)[1] + P['l']),
           'R from band': (Ssum(right, iB[0])[0] - P['A'], Ssum(right, iB[0])[1] + P['a']), 'W = E': (W - P['E'], arb(0)),
           'path length = E': (P['len'] - P['E'], arb(0))}
    return {n: '%.1e' % max(abs(float(u.mid())), abs(float(v.mid()))) for n, (u, v) in res.items()}
if __name__ == '__main__':
    lo, hi, prog = mpf(sys.argv[1]), mpf(sys.argv[2]), sys.argv[3]
    for kf in ('0.51134', '0.516', '0.52026'): print('identities', kf, identities(kf))
    st = json.load(open(prog)) if os.path.exists(prog) else {}
    def split(k0, k1, d=0):
        r = check_box(k0, k1)
        if r == 'ok' or d >= 10: return r if r == 'ok' else f'{r} @[{k0},{k1}]'
        mm = (k0+k1)/2; x = split(k0, mm, d+1)
        return x if x != 'ok' else split(mm, k1, d+1)
    k = lo; bx = []
    while k < hi: bx.append((k, min(k + mpf('0.0001'), hi))); k = bx[-1][1]
    for i, (a, b) in enumerate(bx):
        if str(i) in st: continue
        st[str(i)] = [str(a), str(b), split(a, b)]
        if i % 10 == 0: json.dump(st, open(prog, 'w')); print(f'{len(st)}/{len(bx)} fails={sum(v[2] != "ok" for v in st.values())}', flush=True)
    json.dump(st, open(prog, 'w'))
    bad = [v for v in st.values() if v[2] != 'ok']
    print('TOTAL', len(st), 'fails', len(bad), bad[:4])
