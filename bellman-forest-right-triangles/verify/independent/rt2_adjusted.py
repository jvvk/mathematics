"""Claude: rigorous check of RT2's ADJUSTED sharp weights (lambda > |b - t|) with engine2. No Codex code or data."""
from boxes import ball
import json, os, sys
from flint import arb, ctx
from mpmath import mpf
import engine2 as E2, rt2_direct as m, rt2_sharp_rig as S
ctx.prec = 160
DEL = arb('0.04').atan()
def pos(x):
    if x > 0: return x
    if x < 0: return arb(0)
    return arb(0).union(x)
def adjusted_box(k0, k1, l0, l1):
    pr = S.params(k0, k1)
    if pr is None: return 'root'
    km, kb, L, Pb, Pm = pr
    lb = ball(l0, l1); lm = arb(str((l0+l1)/2))
    tb, tm = kb.atan(), km.atan()
    if not (abs(Pb['b'] - tb) < lb.upper() if False else True): pass
    # applicability: lambda > |b-t| somewhere in the box, else skip
    if (abs(Pb['b'] - tb) - lb) > 0: return 'n/a'
    def P_of(k, P, lam):
        R = 1/k + k; t = k.atan(); c = t.cos(); a, b = P['a'], P['b']
        u = t - lam; H = pos(b - u); v = b - 2*H; sl, sH = lam.sin(), H.sin()
        Dl = arb('0.8')*sl*sH; se = b.sin() - Dl; ce = (1 - se*se).sqrt(); e = (se/ce).atan()
        J = pos(e - t); Vp = e - 2*J
        Qx, Qy = 2*c*sl*sH, 2*c*lam.cos()*sH
        T = 2*a.sin() + Dl; q = (2*a.sin() - Qy)/R
        pq = a.cos() - (b.sin() - a.sin() + k*(a.cos() - b.cos()) + se - a.sin() + k*(a.cos() - ce))/R
        return dict(R=R, t=t, c=c, a=a, b=b, u=u, H=H, v=v, sl=sl, sH=sH, Dl=Dl, se=se, ce=ce, e=e, J=J, Vp=Vp,
                    Qx=Qx, Qy=Qy, T=T, q=q, p=pq - q)
    A_b, A_m = P_of(kb, Pb, lb), P_of(km, Pm, lm)
    A = A_b; k = kb
    # side conditions
    if not (kb - arb('0.652') > 0): return 'k<.652'
    if not (A['sH'] < arb('0.1')): return 'sH'
    if not (arb('0.8')*(k*A['se'] + A['ce'] - 1)/A['ce'] - arb('1.02')*A['sH'] > 0): return 'gain-ineq'
    if not (A['p'] > 0 and A['q'] > 0): return 'masses'
    sel = lambda name: (lambda kk: A_m[name] if kk is km else A_b[name])
    atoms = [(lambda kk: arb(0), sel('p'), 'p'), (lambda kk: E2.PI, sel('q'), 'q'),
             (sel('u'), lambda kk: 2*(A_m if kk is km else A_b)['sH']/(A_m if kk is km else A_b)['R'], 'aU', (1,)),
             (lambda kk: E2.PI + kk.atan(), lambda kk: 2*(A_m if kk is km else A_b)['J'].sin()/(A_m if kk is km else A_b)['R'], 'aJ')]
    bands = [(sel('a'), sel('v'), lambda kk: 1/(1/kk + kk), 'B1'),
             (lambda kk: E2.PI + sel('a')(kk), lambda kk: E2.PI + sel('Vp')(kk), lambda kk: 1/(1/kk + kk), 'B2')]
    eLm, eLb = tm - A_m['v'], tb - A_b['v']
    # Q-vector of the atom at u = t - lam: analytically at left angle lam >= 0 with outward vector (Qx, Qy)
    qel = E2.Elem('atom', 'L', lb, lb, (A_b['Qx'], A_b['Qy']), ['aUQ'], float(lm.mid()), float(lm.mid()))
    try:
        left, right, W = E2.build(km, kb, atoms, bands, A['T'], {'L': [(eLm, eLb), (lm, lb)], 'R': []}, explicit=[qel])
    except ValueError as ex:
        return f'build {ex}'
    okL, iL, fL = E2.check(left, W, L, early_from=eLm, late_upto=lm)
    if not okL: return f'left {iL}'
    okR, iR, fR = E2.check(right, W, L)
    if not okR: return f'right {iR}'
    # tight-family inequalities
    c, b, sa = A['c'], A['b'], A['a'].sin(); mm = A['sl']*A['sH']
    if not (2*sa - A['Qy'] > 0): return 'Qy'   # Qy >= 0 by definition (H is a positive part)
    if not (4*c*b.cos() - arb('1.6')*b.sin() - (4*c*c + arb('0.64'))*mm > 0): return 'adj-norm'
    nQ = (arb(-1), 1/k)
    if A_m['v'] > A_m['a']:
        Uv = E2.outward('L', E2.band_integral(nQ, A['a'], A['v'], 1/A['R']))
        if not (sa - Uv[1] > 0): return 'Uv_y'
    Z = -right[-1].vec[1]
    UVp = E2.outward('R', E2.band_integral(nQ, E2.PI + A['a'], E2.PI + A['Vp'], 1/A['R'])) if A_m['Vp'] > A_m['a'] else (arb(0), arb(0))
    if not (Z > 0 and 2*sa - Z + UVp[1] > 0): return 'Z'
    return 'ok'
def split(k0, k1, l0, l1, d=0):
    r = adjusted_box(k0, k1, l0, l1)
    if r in ('ok', 'n/a') or d >= 8: return r if r in ('ok', 'n/a') else f'{r} @k[{k0},{k1}] l[{l0},{l1}]'
    mk, ml = (k0+k1)/2, (l0+l1)/2
    for a in [(k0, mk, l0, ml), (k0, mk, ml, l1), (mk, k1, l0, ml), (mk, k1, ml, l1)]:
        x = split(*a, d+1)
        if x not in ('ok', 'n/a'): return x
    return 'ok'
def outside_ok(k0, k1):
    pr = S.params(k0, k1)
    if pr is None: return False
    km, kb, L, Pb, Pm = pr
    return bool(abs(Pb['b'] - kb.atan()) - DEL > 0)
if __name__ == '__main__':
    prog = 'rt2_adjusted.json'
    st = json.load(open(prog)) if os.path.exists(prog) else {}
    # (1) outside the window the ordinary case always applies: |b-t| > atan(.04)
    if 'outside' not in st:
        bad = []
        for lo, hi in ((mpf('0.57735'), mpf('0.6565')), (mpf('0.6855'), mpf('0.7'))):
            k = lo
            while k < hi:
                k1 = min(k + mpf('0.0005'), hi)
                ok = outside_ok(k, k1) or all(outside_ok(k + (k1-k)*i/8, k + (k1-k)*(i+1)/8) for i in range(8))
                if not ok: bad.append(str(k))
                k = k1
        st['outside'] = bad; json.dump(st, open(prog, 'w')); print('outside window failures:', bad, flush=True)
    kw, lw = mpf('0.00025'), mpf('0.04')/16
    k = mpf('0.6565'); idx = 0
    while k < mpf('0.6855'):
        k1 = min(k + kw, mpf('0.6855'))
        for j in range(16):
            key = f'{idx}:{j}'
            if key in st: continue
            l0, l1 = lw*j, lw*(j+1)
            st[key] = [str(k), str(k1), str(l0), str(l1), split(k, k1, l0, l1)]
        idx += 1; k = k1
        if idx % 10 == 0:
            json.dump(st, open(prog, 'w'))
            print(idx, 'k-boxes; fails', sum(1 for kk, v in st.items() if kk != 'outside' and v[-1] not in ('ok', 'n/a')), flush=True)
    json.dump(st, open(prog, 'w'))
    bad = [v for kk, v in st.items() if kk != 'outside' and v[-1] not in ('ok', 'n/a')]
    nok = sum(1 for kk, v in st.items() if kk != 'outside' and v[-1] == 'ok')
    print('TOTAL ok', nok, 'n/a', sum(1 for kk, v in st.items() if kk != 'outside' and v[-1] == 'n/a'), 'fails', len(bad), bad[:4])
