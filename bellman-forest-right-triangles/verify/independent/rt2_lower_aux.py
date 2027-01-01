"""Claude: RT2 direct auxiliary pairs on [.5203, .564] (dweights.json as data only) with engine.py; targets C_k
(own Krawczyk, rt2_asym) and V_k (own root bracket)."""
from boxes import ball
import json, math, os, sys
from flint import arb, ctx
from mpmath import mpf
import engine as E, rt2_asym as AS
ctx.prec = 160
DW = json.load(open('../certificates/RT2/dweights.json'))
ANG = [lambda k: arb(0), lambda k: E.PI, lambda k: k.atan(), lambda k: E.PI + k.atan(), lambda k: k.atan()/2,
       lambda k: E.PI + k.atan()/2, lambda k: E.PI/2 + k.atan()]
def poly_F(k, z):
    r = 1/k; c = 1/(1+k*k).sqrt(); y = 1 - c; X = 1 - r*z; m = X - 2*y
    b = (z/y).atan(); a = (z/m).atan()
    return 2*b.sin() + a.sin() - r*a.cos(), 2*(y*y+z*z).sqrt() + (m*m+z*z).sqrt(), dict(a=a, b=b, y=y, X=X, m=m, z=z)
def zroot(kf):
    lo, hi = 1e-4, 0.3
    k = arb(repr(kf))
    for _ in range(90):
        mid = (lo+hi)/2
        if poly_F(k, arb(repr(mid)))[0] < 0: lo = mid
        else: hi = mid
    return (lo+hi)/2
def V_enclose(k0, k1):
    kb = ball(k0, k1)
    z0, z1 = zroot(float(k0)), zroot(float(k1))
    for pad in (1e-12, 1e-10, 1e-8, 1e-6, 1e-5, 1e-4):
        zl, zh = min(z0, z1) - pad, max(z0, z1) + pad
        if poly_F(kb, arb(repr(zl)))[0] < 0 and poly_F(kb, arb(repr(zh)))[0] > 0:
            return poly_F(kb, arb(repr((zl+zh)/2), repr((zh-zl)/2*1.0000001)))
    return None
def C_enclose(k0, k1):
    kb, K = AS.krawczyk(k0, k1)
    if K is None: return None
    return AS.derived(kb, K)
def weights(kb, case):
    i = int(math.floor((float(kb.mid()) - 0.520)/0.002 + 1e-12)); i = max(0, min(i, 24))
    lam = (kb - (arb('0.520') + arb('0.002')*i))/arb('0.002')
    return [(arb(DW[i][case][j]) + (arb(DW[i+1][case][j]) - arb(DW[i][case][j]))*lam)*arb('1e-7') for j in range(8)]
def code(cd, t):
    return [{'early_from': t/2}, {'late_upto': t/2, 'early_from': t}, {'late_upto': t}][cd]
def check_box(k0, k1, report_slack=False):
    kb = ball(k0, k1); km = arb(str((k0+k1)/2)); t = km.atan()
    if float(k1) <= 0.556 + 1e-15:
        Cr = C_enclose(k0, k1)
        if Cr is None: return 'krawczyk'
        target = Cr[0]; cases = range(8)
    else:
        Vr = V_enclose(k0, k1)
        if Vr is None: return 'vroot'
        target = Vr[1]; cases = [0, 1, 3, 4, 5, 6, 7]
    slack = []
    for case in cases:
        row = weights(kb, case)
        if any(v < 0 for v in row): return f'neg {case}'
        atoms = [(ANG[j], (lambda k, v=row[j]: v)) for j in range(7)]
        left, right, W, st = E.build_lists(km, kb, atoms, row[7])
        if left is None: return f'build {case} {st}'
        Lc, Rc = divmod(case, 3)
        ok, why = E.certify(left, right, W, target, code(Lc, t), code(Rc, t))
        if not ok: return f'case {case} {why}'
    return 'ok'
def split(k0, k1, d=0):
    r = check_box(k0, k1)
    if r == 'ok' or d >= 8: return r if r == 'ok' else f'{r} @[{k0},{k1}]'
    mm = (k0+k1)/2; x = split(k0, mm, d+1)
    return x if x != 'ok' else split(mm, k1, d+1)
if __name__ == '__main__':
    prog = 'rt2_lower_aux.json'; st = json.load(open(prog)) if os.path.exists(prog) else {}
    k = mpf('0.5203'); bx = []
    while k < mpf('0.564'):
        k1 = min(k + mpf('0.0002'), mpf('0.564'))
        if k < mpf('0.556') < k1: k1 = mpf('0.556')
        bx.append((k, k1)); k = k1
    for i, (a, b) in enumerate(bx):
        if str(i) in st: continue
        st[str(i)] = [str(a), str(b), split(a, b)]
        if i % 20 == 0: json.dump(st, open(prog, 'w')); print(f'{len(st)}/{len(bx)} fails={sum(v[2] != "ok" for v in st.values())}', flush=True)
    json.dump(st, open(prog, 'w'))
    bad = [v for v in st.values() if v[2] != 'ok']
    print('TOTAL', len(st), 'fails', len(bad), bad[:4])
