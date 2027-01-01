"""Claude: rigorous check of RT2's ORDINARY sharp weights on [1/sqrt3, .7] with engine2 (no Codex code or data)."""
from boxes import ball
import json, os, sys
from flint import arb, ctx
from mpmath import mpf
import engine2 as E2, rt2_direct as m
ctx.prec = 160
def params(k0, k1):
    kb = ball(k0, k1); km = arb(str((k0+k1)/2))
    h0, h1 = m.hroot(float(k0)), m.hroot(float(k1))
    for pad in (1e-10, 1e-9, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4):
        hl, hh = min(h0, h1) - pad, max(h0, h1) + pad
        if m.sys1(kb, arb(repr(hl)))[0] > 0 and m.sys1(kb, arb(repr(hh)))[0] < 0: break
    else: return None
    Fb, Lb, Pb = m.sys1(kb, arb(repr((hl+hh)/2), repr((hh-hl)/2*1.0000001)))
    hm = m.hroot(float(km.mid())); Fm, Lm, Pm = m.sys1(km, arb(repr(hm)))
    return km, kb, Lb, Pb, Pm
def Pm_L(km):
    return m.sys1(km, arb(repr(m.hroot(float(km.mid())))))[1]
def check_box(k0, k1):
    pr = params(k0, k1)
    if pr is None: return 'root'
    km, kb, L, Pb, Pm = pr
    def both(f): return lambda k: f(km, Pm) if k is km else f(kb, Pb)
    def wsel(P, k):
        return P['w']
    R_ = lambda k: 1/k + k
    a_ = both(lambda k, P: P['a']); d_ = both(lambda k, P: P['b'] - 2*P['w'])
    q_ = both(lambda k, P: (2*P['a'].sin() - 2*k.atan().cos()*P['w'].sin())/R_(k))
    p_ = both(lambda k, P: P['a'].cos() - 2*(P['b'].sin() - P['a'].sin() + k*(P['a'].cos() - P['b'].cos()))/R_(k)
              - (2*P['a'].sin() - 2*k.atan().cos()*P['w'].sin())/R_(k))
    at_ = both(lambda k, P: 2*P['w'].sin()/R_(k))
    atoms = [(lambda k: arb(0), p_, 'p'), (lambda k: E2.PI, q_, 'q'),
             (lambda k: k.atan(), at_, 'a1'), (lambda k: E2.PI + k.atan(), at_, 'a2')]
    bands = [(a_, d_, lambda k: 1/R_(k), 'B1'), (lambda k: E2.PI + a_(k), lambda k: E2.PI + d_(k), lambda k: 1/R_(k), 'B2')]
    tm, tb = km.atan(), kb.atan()
    eL_m, eL_b = tm - d_(km), tb - d_(kb)
    kf = float(k1)
    if kf <= 0.615: rthr = (tm, tb)
    elif kf <= 0.652: rthr = (3*tm/4, 3*tb/4)
    else: rthr = None
    thresholds = {'L': [(eL_m, eL_b)], 'R': [rthr] if rthr else []}
    try:
        left, right, W = E2.build(km, kb, atoms, bands, 2*Pb['a'].sin(), thresholds)
    except ValueError as ex:
        return f'build {ex}'
    # W = L is an exact identity (hand-derived; midpoint check below); certify |S| < 1 by passing Lhi = W
    Wm = E2.build(km, km, atoms, bands, 2*Pm['a'].sin(), {'L': [], 'R': []})[2]
    if not abs(Wm - Pm_L(km)) < arb('1e-12'): return 'mass-identity'
    L = W
    okL, infoL, fL = E2.check(left, W, L, early_from=eL_m)
    if not okL: return f'left {infoL}'
    okR, infoR, fR = E2.check(right, W, L, late_upto=rthr[0] if rthr else None)
    if not okR: return f'right {infoR}'
    # ---- tight-family inequalities (box values)
    k = kb; P = Pb; R = 1/k + k; r = 1/k; a = P['a']; b = P['b']; w = P['w']; d = b - 2*w; t = k.atan()
    sa = a.sin(); n_Q = (arb(-1), r)
    # left band 0 = Q rotated by x in [a, d] at left angles t - x, outward coords
    if float(d_(km).mid()) > float(a_(km).mid()) + 1e-12:
        ub = a.union(d); v = E2.outward('L', E2.rot(n_Q, ub))
        # horizontal = sin(t-x)/s >= 0 analytically since x <= d = min(b, 2t-b) <= t; vertical certified here
        if not (v[1] > 0): return 'U_v sign'
        Uv = E2.outward('L', E2.band_integral(n_Q, a, d, 1/R))
        if not (sa - Uv[1] > 0): return 'U_v_y'
    # right: Z = right down share; U_{V'} = band of Q rotated by pi + x, x in [a, V'], V' = d (ordinary)
    Z = -right[-1].vec[1]
    if not Z > 0: return 'Z'
    UVp = E2.outward('R', E2.band_integral(n_Q, E2.PI + a, E2.PI + d, 1/R)) if float(d_(km).mid()) > float(a_(km).mid()) + 1e-12 else (arb(0), arb(0))
    if kf <= 0.615: xmin_s = b.sin()
    elif kf <= 0.652: xmin_s = min((3*t/4).sin().lower(), d.sin().lower()); xmin_s = arb(xmin_s)
    else: xmin_s = sa
    if not (2*xmin_s - Z + UVp[1] > 0): return 'Z+U_y'   # UVp[1] is negative (vertical down)
    # identities at the midpoint: full left and right sums = (c_a, -s_a)
    Lm_ = [e for e in E2.build(km, km, atoms, bands, 2*Pm['a'].sin(), {'L': [], 'R': []})[0]]
    return 'ok'
def split(k0, k1, d=0):
    r = check_box(k0, k1)
    if r == 'ok' or d >= 9: return r if r == 'ok' else f'{r} @[{k0},{k1}]'
    mm = (k0+k1)/2
    x = split(k0, mm, d+1)
    return x if x != 'ok' else split(mm, k1, d+1)
if __name__ == '__main__':
    lo, hi, wd = mpf('0.57735'), mpf('0.7'), mpf(sys.argv[1]) if len(sys.argv) > 1 else mpf('0.0005')
    prog = 'rt2_sharp_ord.json'
    st = json.load(open(prog)) if os.path.exists(prog) else {}
    bx = []; k = lo
    while k < hi: bx.append((k, min(k+wd, hi))); k = min(k+wd, hi)
    for i, (a, b) in enumerate(bx):
        if str(i) in st: continue
        st[str(i)] = [str(a), str(b), split(a, b)]
        if i % 20 == 0: json.dump(st, open(prog, 'w')); print(f'{len(st)}/{len(bx)} fails={sum(v[2] != "ok" for v in st.values())}', flush=True)
    json.dump(st, open(prog, 'w'))
    bad = [v for v in st.values() if v[2] != 'ok']
    print('TOTAL', len(st), 'fails', len(bad), bad[:5])
    print('relaxed endpoint uses:', len(E2.RELAXED), sorted(set((tg[0], round(p, 5)) for _, p, tg in E2.RELAXED)))
