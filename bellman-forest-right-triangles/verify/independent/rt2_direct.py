"""Claude: RT2 direct on [1/sqrt3, 0.7]. Rigorous enclosure of the claimed value (2) via system (1), and the eight
auxiliary atom cases certified with engine.py (weights.json from Codex used as data only). Resumable progress file."""
from boxes import ball
import json, math, os, sys
from flint import arb, ctx
from mpmath import mpf
import engine as E
ctx.prec = 160
WJ = json.load(open('../certificates/RT2/weights.json'))
DELTA = arb('0.04').atan()
def sys1(k, h):
    r = 1/k; R = r + k; t = k.atan()
    a = 2*h.atan(); sa = 2*h/(1+h*h); ca = (1-h*h)/(1+h*h)
    sb = (r*ca - sa)/2; cb = (1 - sb*sb).sqrt(); b = (sb/cb).atan()
    bt = b - t
    if bt < 0: w = arb(0)
    elif bt > 0: w = bt
    else: w = arb(0).union(bt) if hasattr(arb, 'union') else arb((bt.upper()/2), (bt.upper()/2))
    z = (1 + (k*sb + 1 - 2*w.cos())/cb)/R; X = 1 - r*z; y = (k - h)/R
    F = z*(ca/sa + r) - 1 + 2*y
    L = ca + 2/R*(b - a - sb + sa - k*(ca - cb) - 2*(w - w.sin()))
    return F, L, dict(a=a, b=b, w=w, z=z, X=X, y=y)
def hroot(kf):
    lo, hi = 0.125, 0.18
    for _ in range(80):
        m = (lo+hi)/2
        F = sys1(arb(repr(kf)), arb(repr(m)))[0]
        if F > 0: lo = m
        else: hi = m
    return (lo+hi)/2
def L_enclose(k0, k1):
    k = ball(k0, k1)
    h0, h1 = hroot(float(k0)), hroot(float(k1))
    for pad in (1e-10, 1e-9, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 3e-4):
        hl, hh = min(h0, h1) - pad, max(h0, h1) + pad
        if sys1(k, arb(repr(hl)))[0] > 0 and sys1(k, arb(repr(hh)))[0] < 0:
            return sys1(k, arb(repr((hl+hh)/2), repr((hh-hl)/2 * 1.0000001)))[1]
    return None
ANG = [lambda k: arb(0), lambda k: E.PI, lambda k: k.atan(), lambda k: E.PI + k.atan(), lambda k: k.atan()/2,
       lambda k: E.PI + k.atan()/2, lambda k: E.PI/2 + k.atan(), lambda k: k.atan() - DELTA,
       lambda k: E.PI + 3*k.atan()/4, lambda k: E.PI + 7*k.atan()/8]
def weights(kb, case):
    x = (kb - arb('0.577'))/arb('0.005')
    i = int(math.floor((float(kb.mid()) - 0.577)/0.005 + 1e-12)); i = max(0, min(i, 24))
    lam = x - i
    row = [(arb(WJ[i][case][j]) + (arb(WJ[i+1][case][j]) - arb(WJ[i][case][j]))*lam)*arb('1e-7') for j in range(11)]
    return row
def conds(case, t):
    L = {0: {'late_upto': t}, 1: {'late_upto': t}, 2: {'late_upto': t}, 3: {'early_from': t, 'late_upto': DELTA}}.get(case, {'early_from': t})
    Rr = {0: {'early_from': t/2}, 1: {'late_upto': t/2, 'early_from': t}, 2: {'late_upto': t}, 3: {},
          4: {'early_from': t/2}, 5: {'late_upto': t/2, 'early_from': 3*t/4}, 6: {'late_upto': 3*t/4, 'early_from': 7*t/8},
          7: {'late_upto': 7*t/8, 'early_from': t}}[case]
    return L, Rr
def cases_at(k1):
    if k1 <= 0.615: return range(8)
    if k1 <= 0.652: return range(6)
    return range(4)
def check_box(k0, k1):
    L = L_enclose(k0, k1)
    if L is None: return 'root-fail'
    kb = ball(k0, k1); km = arb(str((k0+k1)/2))
    t = km.atan()
    for case in cases_at(float(k1)):
        row = weights(kb, case)
        if any(m < 0 for m in row): return f'negative-mass case {case}'
        atoms = [(ANG[j], (lambda k, m=row[j]: m)) for j in range(10)]
        left, right, W, st = E.build_lists(km, kb, atoms, row[10])
        if left is None: return f'build {st} case {case}'
        cl, cr = conds(case, t)
        ok, why = E.certify(left, right, W, L, cl, cr)
        if not ok: return f'case {case}: {why}'
    return 'ok'
def split(k0, k1, d=0):
    r = check_box(k0, k1)
    if r == 'ok' or d >= 10: return r if r == 'ok' else f'{r} @[{k0},{k1}]'
    m = (k0+k1)/2
    a = split(k0, m, d+1)
    return a if a != 'ok' else split(m, k1, d+1)
if __name__ == '__main__':
    lo, hi, wd = mpf('0.57735'), mpf('0.7'), mpf(sys.argv[1]) if len(sys.argv) > 1 else mpf('0.0005')
    prog = 'rt2_direct_aux.json'
    st = json.load(open(prog)) if os.path.exists(prog) else {}
    boxes = []; k = lo
    while k < hi: boxes.append((k, min(k+wd, hi))); k = min(k+wd, hi)
    for i, (a, b) in enumerate(boxes):
        if str(i) in st: continue
        st[str(i)] = [str(a), str(b), split(a, b)]
        if i % 20 == 0: json.dump(st, open(prog, 'w')); print(f'{len(st)}/{len(boxes)} fails={sum(v[2] != "ok" for v in st.values())}', flush=True)
    json.dump(st, open(prog, 'w'))
    bad = [v for v in st.values() if v[2] != 'ok']
    print('TOTAL', len(st), 'boxes; failures', len(bad), bad[:6])
