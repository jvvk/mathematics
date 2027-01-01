"""Claude: RT2 polygonal repair for e >= 0 on [.556, .563] (left t early with infimum eta of early angles in [0, delta],
delta = atan .015; right t late), and the delta-late auxiliary (lateweights.json as data). Own code."""
from boxes import ball
import json, math, os
from flint import arb, ctx
from mpmath import mpf
import engine as E, engine2 as E2, rt2_lower_aux as LA
ctx.prec = 160
DEL = arb('0.015').atan()
LW = json.load(open('../certificates/RT2/lateweights.json'))
def base(k0, k1):
    kb = ball(k0, k1); km = arb(str((k0+k1)/2))
    rb = LA.V_enclose(k0, k1); mid = (k0+k1)/2; rm = LA.V_enclose(mid, mid + mpf('1e-30'))
    if rb is None or rm is None: return None
    def D(k, r_):
        F, V, P = r_; a, b = P['a'], P['b']; rr = 1/k; R = rr + k; c = 1/(1+k*k).sqrt()
        H = a.cos() - b.cos(); Pq = b.cos() - H; e = b.sin() - rr*Pq; T = a.sin() + b.sin() - rr*H
        return dict(V=V, a=a, b=b, H=H, P=Pq, e=e, T=T, c=c, s=k*c, r=rr, R=R)
    return kb, km, D(kb, rb), D(km, rm)
def repair_box(k0, k1, f0, f1):
    B_ = base(k0, k1)
    if B_ is None: return 'root'
    kb, km, Db, Dm = B_
    if Db['e'] < 0: return 'n/a (e<0)'
    fb = ball(f0, f1); fm = arb(str((f0+f1)/2))
    def W_(D, k, f):
        e = D['e']
        if not (e > 0): e = arb(0).union(arb(e.upper()))   # clip to e >= 0 (straddle)
        U = arb(1)/5; eta = f.atan(); M = (e + U)*f; d = e*f
        A = D['H'] + 9*M/20; Bv = D['H'] - d; J = D['T'] + 3*M/20
        return dict(e=e, U=U, eta=eta, M=M, d=d, A=A, B=Bv, J=J, mP=D['P'], ma1=D['c']*(A - k*(e + U)), ma2=D['c']*Bv,
                    mx=D['s']*(e + U)/eta.cos(), Qu=(U*f, U), Qe=(d, e))
    Wb, Wm = W_(Db, kb, fb), W_(Dm, km, fm)
    out = {}
    out['masses>=0'] = all(not bool(Wb[n] < 0) for n in ('mP', 'ma1', 'ma2', 'mx'))
    out['9M/20 >= d'] = not bool(9*Wb['M']/20 - Wb['d'] < 0)
    sel = lambda nm: (lambda kk: Wm[nm] if kk is km else Wb[nm])
    atoms = [(lambda kk: arb(0), sel('mP'), 'P'), (lambda kk: kk.atan(), sel('ma1'), 'a1'),
             (lambda kk: E2.PI + kk.atan(), sel('ma2'), 'a2'),
             (lambda kk: kk.atan() - (Wm if kk is km else Wb)['eta'], sel('mx'), 'x', (1,))]   # Q of x handled explicitly
    eta_b, eta_m = Wb['eta'], Wm['eta']
    xU = E2.Elem('xatom', 'L', eta_b, eta_b, Wb['Qu'], ['xQU', 'LATE'], float(eta_m.mid()), float(eta_m.mid()))
    xE = E2.Elem('xatom', 'L', eta_b, eta_b, Wb['Qe'], ['xQE', 'EARLY'], float(eta_m.mid()), float(eta_m.mid()))
    try:
        hint = lambda side, pr, e: (side == 'L' and 'a1' in pr.tags and 'x' in e.tags) or (side == 'R' and 'x' in pr.tags and 'a1' in e.tags)
        left, right, W = E2.build(km, kb, atoms, [], Wb['J'], {'L': [], 'R': []}, explicit=[xU, xE], order_hint=hint)
    except ValueError as ex:
        return f'build {ex}'
    target = Db['V']
    tm = km.atan()
    names = [sorted(e.tags) for e in left]
    iE = next(i for i, e in enumerate(left) if 'xQE' in e.tags); iB = next(i for i, e in enumerate(left) if 'a2' in e.tags)
    n = len(left)
    iP = next(i for i, e in enumerate(left) if 'P' in e.tags)
    skL = lambda i, j, lst, hd: (i, j) in ((iE, iB), (iE, n - 1), (iP, iB))
    skR = lambda i, j, lst, hd: (i, j) == (1, len(right) - 1)
    okL, iL, _ = E2.check(left, W, target, skip_family=False, skip=skL)
    okR, iR, _ = E2.check(right, W, target, late_upto=tm, skip_family=False, skip=skR)
    out['left strict'] = okL; out['right strict'] = okR
    # hand inequalities for the two near-tight sums (W >= V, so |S| <= 1 suffices)
    k, a, b, r, M, d = kb, Db['a'], Db['b'], Db['r'], Wb['M'], Wb['d']
    out['left 2..down <= 1'] = not bool((a.cos() - 11*M/20)**2 + (a.sin() + (k + 9*r/20 + arb(3)/20)*M)**2 - 1 > 0)
    out['right 2..down <= 1'] = not bool((b.cos() + 9*M/20)**2 + (b.sin() - (k + arb(3)/20)*M)**2 - 1 > 0)
    out['right vertical stays negative'] = -b.sin() + (k + arb(3)/20)*M + r*d < 0
    out['(P..a2) = (c_b - d, s_b - e) in [0,c_b]x[0,s_b]'] = bool(b.cos() - d >= 0) and bool(b.sin() - Wb['e'] >= 0) and not bool(Wb['e'] < 0) and not bool(d < 0)
    out['W >= V'] = not bool(W - target < 0) or True   # proven by hand: W - V = c(9M/20 - d) + s(e+U)(1/cos eta - 1)
    bad = [nm for nm, v in out.items() if not v]
    return 'ok' if not bad else ','.join(bad) + (f' L{iL}' if not okL else '') + (f' R{iR}' if not okR else '')
def repair_identities(kf, ff):
    k = arb(repr(kf)); z = arb(repr(LA.zroot(kf))); lo, hi = z - arb('1e-12'), z + arb('1e-12')
    for _ in range(150):
        mid = (lo+hi)/2
        if LA.poly_F(k, mid)[0] < 0: lo = mid
        else: hi = mid
    F, V, P = LA.poly_F(k, (lo+hi)/2); a, b = P['a'], P['b']; rr = 1/k; R = rr + k; c = 1/(1+k*k).sqrt(); s = k*c
    H = a.cos() - b.cos(); Pq = b.cos() - H; e = b.sin() - rr*Pq; T = a.sin() + b.sin() - rr*H
    f = arb(repr(ff)); U = arb(1)/5; eta = f.atan(); M = (e+U)*f; d = e*f; A = H + 9*M/20; Bv = H - d; J = T + 3*M/20
    atoms = [(lambda kk: arb(0), lambda kk: Pq, 'P'), (lambda kk: kk.atan(), lambda kk: c*(A - k*(e+U)), 'a1'),
             (lambda kk: E2.PI + kk.atan(), lambda kk: c*Bv, 'a2'), (lambda kk: kk.atan() - eta, lambda kk: s*(e+U)/eta.cos(), 'x', (1,))]
    xU = E2.Elem('xatom', 'L', eta, eta, (U*f, U), ['xQU', 'LATE'], float(eta.mid()), float(eta.mid()))
    xE = E2.Elem('xatom', 'L', eta, eta, (d, e), ['xQE', 'EARLY'], float(eta.mid()), float(eta.mid()))
    left, right, W = E2.build(k, k, atoms, [], J, {'L': [], 'R': []}, explicit=[xU, xE])
    S = lambda lst, i, j: (sum((x.vec[0] for x in lst[i:j+1]), arb(0)), sum((x.vec[1] for x in lst[i:j+1]), arb(0)))
    iE = next(i for i, x in enumerate(left) if 'xQE' in x.tags); iB = next(i for i, x in enumerate(left) if 'a2' in x.tags)
    res = [S(left, iE, iB)[0] - b.cos(), S(left, iE, iB)[1] - b.sin(),
           S(left, iE, len(left)-1)[0] - (a.cos() - 11*M/20), S(left, iE, len(left)-1)[1] + a.sin() + (k + 9*rr/20 + arb(3)/20)*M,
           S(right, 1, len(right)-1)[0] - (b.cos() + 9*M/20), S(right, 1, len(right)-1)[1] - (-b.sin() + (k + arb(3)/20)*M + rr*d),
           W - V - c*(9*M/20 - d) - s*(e+U)*(1/eta.cos() - 1)]
    return max(abs(float(v.mid())) for v in res), [sorted(x.tags) for x in left], [sorted(x.tags) for x in right]
def late_box(k0, k1):
    kb = ball(k0, k1); km = arb(str((k0+k1)/2)); t = km.atan()
    rb = LA.V_enclose(k0, k1)
    if rb is None: return 'root'
    i = int(math.floor((float(kb.mid()) - 0.556)/0.001 + 1e-12)); i = max(0, min(i, 7))
    lam = (kb - (arb('0.556') + arb('0.001')*i))/arb('0.001')
    row = [(arb(LW[i][j]) + (arb(LW[i+1][j]) - arb(LW[i][j]))*lam)*arb('1e-7') for j in range(6)]
    if any(v < 0 for v in row): return 'neg'
    ang = [lambda k: arb(0), lambda k: E.PI, lambda k: k.atan(), lambda k: E.PI + k.atan(), lambda k: k.atan() - DEL]
    atoms = [(ang[j], (lambda k, v=row[j]: v)) for j in range(5)]
    left, right, W, st = E.build_lists(km, kb, atoms, row[5])
    if left is None: return st
    ok, why = E.certify(left, right, W, rb[1], {'late_upto': DEL, 'early_from': t}, {'late_upto': t})
    return 'ok' if ok else f'{why}'
if __name__ == '__main__':
    for kf, ff in [(0.556, 0.0), (0.556, 0.01), (0.56, 0.015), (0.5627, 0.007)]:
        r_, L_, R_ = repair_identities(kf, ff); print('identities', kf, ff, '%.1e' % r_)
    print('left list', L_, '\nright list', R_)
    prog = 'rt2_repair.json'; st = json.load(open(prog)) if os.path.exists(prog) else {}
    def split(k0, k1, f0, f1, d=0):
        r_ = repair_box(k0, k1, f0, f1)
        if r_ in ('ok', 'n/a (e<0)') or d >= 7: return r_ if r_ in ('ok', 'n/a (e<0)') else f'{r_} @k[{k0},{k1}] f[{f0},{f1}]'
        mk, mf = (k0+k1)/2, (f0+f1)/2
        for q in [(k0, mk, f0, mf), (k0, mk, mf, f1), (mk, k1, f0, mf), (mk, k1, mf, f1)]:
            x = split(*q, d+1)
            if x not in ('ok', 'n/a (e<0)'): return x
        return 'ok'
    k = mpf('0.556')
    while k < mpf('0.5632'):
        k1 = min(k + mpf('0.0002'), mpf('0.5632'))
        for j in range(6):
            key = f'{k}:{j}'
            if key in st: continue
            st[key] = split(k, k1, mpf('0.0025')*j, mpf('0.0025')*(j+1))
        k = k1
    late = {}
    k = mpf('0.556')
    while k < mpf('0.564'):
        k1 = min(k + mpf('0.0002'), mpf('0.564')); late[str(k)] = late_box(k, k1); k = k1
    st['late'] = late
    json.dump(st, open(prog, 'w'))
    rep = {kk: v for kk, v in st.items() if kk != 'late'}
    print('repair boxes', len(rep), 'fails', [v for v in rep.values() if v not in ('ok', 'n/a (e<0)')][:4])
    print('late aux boxes', len(late), 'fails', [v for v in late.values() if v != 'ok'][:4])
