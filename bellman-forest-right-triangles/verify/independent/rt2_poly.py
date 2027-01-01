"""Claude: RT2 polygonal branch V_k on [.556, 1/sqrt3]: escape inequalities, standard lower bound (e <= 0) for left t
early / right t late, and the half-sum condition (a+b)/2 >= t via a certified derivative sign. Own code."""
from boxes import ball
import json, os, sys
import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, ctx
from mpmath import mpf
import engine2 as E2, rt2_lower_aux as LA
ctx.prec = 160
K13 = mpf(1)/mpf(3).sqrt()
# symbolic derivative of (a+b)/2 - t along the root curve
kS, zS = sp.symbols('k z', positive=True)
cS = 1/sp.sqrt(1+kS**2); yS = 1 - cS; XS = 1 - zS/kS; mS = XS - 2*yS
aS, bS = sp.atan(zS/mS), sp.atan(zS/yS)
FS = 2*sp.sin(bS) + sp.sin(aS) - sp.cos(aS)/kS
zp = -sp.diff(FS, kS)/sp.diff(FS, zS)
dh = sp.diff((aS + bS)/2 - sp.atan(kS), kS) + sp.diff((aS + bS)/2, zS)*zp
fdh = sp.lambdify((kS, zS), dh, modules=[{'sqrt': lambda v: v.sqrt() if isinstance(v, arb) else arb(v).sqrt(),
                                         'atan': lambda v: v.atan() if isinstance(v, arb) else arb(v).atan(),
                                         'sin': lambda v: v.sin(), 'cos': lambda v: v.cos()}])
def params(k0, k1):
    kb = ball(k0, k1)
    r = LA.V_enclose(k0, k1)
    if r is None: return None
    F, V, P = r
    return kb, V, P
def box(k0, k1):
    pr = params(k0, k1)
    if pr is None: return 'root'
    k, V, P = pr
    km = arb(str((k0+k1)/2)); prm = params(k0 + (k1-k0)/2, k0 + (k1-k0)/2 + mpf('1e-30'))
    _, Vm, Pm = prm
    rr = 1/k; R = rr + k; t = k.atan(); s, c = t.sin(), t.cos()
    a, b, y, X, m, z = (P[n] for n in 'a b y X m z'.split())
    vB = (y*y + z*z).sqrt()
    out = {}
    # escape: four noncritical tests, and b < pi/2 for the ordering of projection zeros
    out['esc X/s'] = X/s - 1 > 0
    out['esc b'] = (X - y)*R*b.sin() + vB - 1 > 0
    out['esc t+b'] = (X - y)*R*(t + b).sin() - 1 > 0
    out['esc t+pi/2+b'] = ((X - y)*b.cos() + vB)/s - 1 > 0
    out['m>0'] = m > 0; out['z>0'] = z > 0
    # lower bound, standard weights
    def W_of(PP, kk):
        aa, bb = PP['a'], PP['b']; rk = 1/kk; Rk = rk + kk; cc = 1/(1+kk*kk).sqrt()
        H = aa.cos() - bb.cos(); Pq = bb.cos() - H; e = bb.sin() - rk*Pq; T = aa.sin() + bb.sin() - rk*H
        return dict(H=H, P=Pq, e=e, T=T, p=Pq + e/Rk, q=-e/Rk, cH=cc*H)
    Wb, Wm = W_of(P, k), W_of(Pm, km)
    out['V = P + 2cH (mass identity)'] = abs(V - (Wb['P'] + 2*c*Wb['H'])) < arb('1e-4')
    if Wb['e'] > 0: return 'e>=0 region'
    if not (Wb['e'] < 0):
        # straddle: certify the standard weights for the part of the box where e <= 0 (clip e to <= 0)
        ecl = arb(0).union(arb(Wb['e'].lower())); ecl = arb((ecl.lower() + 0)/2 if False else ecl.mid(), ecl.rad())
        Rk = 1/k + k
        Wb['e'] = ecl; Wb['p'] = Wb['P'] + ecl/Rk; Wb['q'] = -ecl/Rk; Wb['T'] = a.sin() + b.sin() - rr*Wb['H']
        out['straddle clipped'] = True
    out['p>=0'] = Wb['p'] > 0; out['q>=0'] = not bool(Wb['q'] < 0)
    sel = lambda nm: (lambda kk: Wm[nm] if kk is km else Wb[nm])
    atoms = [(lambda kk: arb(0), sel('p'), 'p'), (lambda kk: E2.PI, sel('q'), 'q'),
             (lambda kk: kk.atan(), sel('cH'), 'a1'), (lambda kk: E2.PI + kk.atan(), sel('cH'), 'a2')]
    try:
        left, right, W = E2.build(km, k, atoms, [], Wb['T'], {'L': [], 'R': []})
    except ValueError as ex:
        return f'build {ex}'
    tm = km.atan()
    # tight: left (0,2),(0,3),(0,4); right (0,4),(1,4)  [0-based inclusive indices, n=5]
    skL = lambda i, j, lst, hd: (i, j) in ((0, 1), (0, 2), (0, 3), (0, 4))
    skR = lambda i, j, lst, hd: (i, j) in ((0, 4), (1, 4))
    okL, iL, _ = E2.check(left, W, W, early_from=tm, skip_family=False, skip=skL)
    okR, iR, _ = E2.check(right, W, W, late_upto=tm, skip_family=False, skip=skR)
    out['left strict'] = okL; out['right strict'] = okR
    # hand: (c_a, +-(s_b - rH)) in the unit disk  <=>  -s_a <= s_b - rH <= s_a ; lower side strict, upper via half-sum
    out['left 1-2: q(1+k^2) <= 2(c_b - k s_b)'] = not bool(Wb['q']*(1 + k*k) - 2*(b.cos() - k*b.sin()) > 0)
    out['s_b - rH > -s_a'] = b.sin() - rr*Wb['H'] + a.sin() > 0
    out['d/dk[(a+b)/2 - t] < 0'] = fdh(k, z) < 0
    bad = [n for n, v in out.items() if not v]
    return 'ok' if not bad else ','.join(bad) + (f' L{iL}' if not okL else '') + (f' R{iR}' if not okR else '')
def identities(kf):
    k = arb(repr(kf)); z = arb(repr(LA.zroot(kf)))
    # refine z by bisection in arb at high precision
    lo, hi = z - arb('1e-12'), z + arb('1e-12')
    for _ in range(150):
        mid = (lo + hi)/2
        if LA.poly_F(k, mid)[0] < 0: lo = mid
        else: hi = mid
    F, V, P = LA.poly_F(k, (lo + hi)/2)
    a, b = P['a'], P['b']; r = 1/k; R = r + k; c = 1/(1+k*k).sqrt()
    H = a.cos() - b.cos(); Pq = b.cos() - H; e = b.sin() - r*Pq; T = a.sin() + b.sin() - r*H
    atoms = [(lambda kk: arb(0), lambda kk: Pq + e/R, 'p'), (lambda kk: E2.PI, lambda kk: -e/R, 'q'),
             (lambda kk: kk.atan(), lambda kk: c*H, 'a1'), (lambda kk: E2.PI + kk.atan(), lambda kk: c*H, 'a2')]
    left, right, W = E2.build(k, k, atoms, [], T, {'L': [], 'R': []})
    S = lambda lst, i, j: (sum((e_.vec[0] for e_ in lst[i:j+1]), arb(0)), sum((e_.vec[1] for e_ in lst[i:j+1]), arb(0)))
    res = [S(left, 0, 2)[0] - b.cos(), S(left, 0, 2)[1] - b.sin(), S(left, 0, 4)[0] - a.cos(), S(left, 0, 4)[1] + a.sin(),
           S(right, 1, 4)[0] - b.cos(), S(right, 1, 4)[1] + b.sin(), S(left, 0, 3)[0] - a.cos(), S(left, 0, 3)[1] - (b.sin() - r*H),
           S(right, 0, 4)[0] - a.cos(), S(right, 0, 4)[1] + (b.sin() - r*H), W - V]
    return max(abs(float(v.mid())) for v in res), float(e.mid())
if __name__ == '__main__':
    for kf in [0.556, 0.56, 0.565, 0.57, 0.577]:
        print('identities', kf, '%.1e e=%.4f' % identities(kf))
    kc = arb(str(K13)); print('half-sum at 1/sqrt3 (expect 0):', identities(float(K13))[0])
    prog = 'rt2_poly.json'; st = json.load(open(prog)) if os.path.exists(prog) else {}
    def split(k0, k1, d=0):
        r_ = box(k0, k1)
        if r_ in ('ok', 'e>=0 region') or d >= 8: return r_ if r_ in ('ok', 'e>=0 region') else f'{r_} @[{k0},{k1}]'
        mm = (k0 + k1)/2; x = split(k0, mm, d+1); y_ = split(mm, k1, d+1)
        for v in (x, y_):
            if v not in ('ok', 'e>=0 region'): return v
        return 'ok' if x == y_ == 'ok' else 'mixed'
    k = mpf('0.556'); bx = []
    while k < K13: bx.append((k, min(k + mpf('0.0002'), K13))); k = bx[-1][1]
    for i, (a, b) in enumerate(bx):
        if str(i) in st: continue
        st[str(i)] = [str(a), str(b), split(a, b)]
    json.dump(st, open(prog, 'w'))
    from collections import Counter
    print('TOTAL', len(st), Counter(v[2] if v[2] in ('ok', 'e>=0 region', 'mixed') else 'FAIL' for v in st.values()),
          [v for v in st.values() if v[2] not in ('ok', 'e>=0 region', 'mixed')][:4])
    eregion = [v for v in st.values() if v[2] in ('e>=0 region', 'mixed')]
    print('e>=0 boxes span:', (eregion[0][0], eregion[-1][1]) if eregion else None)
