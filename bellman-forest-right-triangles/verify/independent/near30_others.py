"""Claude: the five other order pairs on [.564, 1/sqrt3] (RT1 near30 rows = RT2 lower.md, as data) with engine.py,
target V_k (own root bracket)."""
from boxes import ball
from flint import arb, ctx
from mpmath import mpf
import engine as E, rt2_lower_aux as LA
ctx.prec = 160
ROWS = [(1, 0, (384136,185295,94545,0,0,244820,0,625500), (382233,194031,83555,0,0,249917,0,614812)),
        (1, 1, (292335,0,125274,225660,63742,193579,0,380982), (309159,0,140121,205676,73897,171522,0,368471)),
        (2, 0, (504637,174543,0,0,0,216517,0,748264), (516561,173626,0,0,0,209953,0,749873)),
        (2, 1, (423462,0,0,236109,0,273006,0,739096), (470135,0,0,213177,0,253699,0,772556)),
        (2, 2, (582737,0,0,257513,0,0,54845,955298), (602489,0,0,253340,0,0,47494,956231))]
K13 = mpf(1)/mpf(3).sqrt()
def lcond(pl, t): return {'early_from': t} if pl == 1 else {'late_upto': t}
def rcond(mi, t): return [{'early_from': t/2}, {'late_upto': t/2, 'early_from': t}, {'late_upto': t}][mi]
def box(k0, k1):
    kb = ball(k0, k1); km = arb(str((k0+k1)/2)); t = km.atan()
    Vr = LA.V_enclose(k0, k1)
    if Vr is None: return 'root'
    u = (1000*kb - 564)/14
    for pl, mi, r1, r2 in ROWS:
        row = [(arb(a) + (arb(b) - arb(a))*u)/1000000 for a, b in zip(r1, r2)]
        if any(v < 0 for v in row): return 'neg'
        atoms = [(LA.ANG[j], (lambda k, v=row[j]: v)) for j in range(7)]
        left, right, W, st = E.build_lists(km, kb, atoms, row[7])
        if left is None: return st
        ok, why = E.certify(left, right, W, Vr[1], lcond(pl, t), rcond(mi, t))
        if not ok: return f'pair ({pl},{mi}) {why}'
    return 'ok'
def split(k0, k1, d=0):
    r = box(k0, k1)
    if r == 'ok' or d >= 8: return r if r == 'ok' else f'{r} @[{k0},{k1}]'
    mm = (k0+k1)/2; x = split(k0, mm, d+1)
    return x if x != 'ok' else split(mm, k1, d+1)
bad = []; k = mpf('0.564'); n = 0
while k < K13:
    k1 = min(k + mpf('0.0001'), K13); r = split(k, k1)
    if r != 'ok': bad.append(r)
    k = k1; n += 1
print(n, 'boxes; failures', bad[:4])
import engine as E2
orig = E.certify
E.certify = lambda l, r, W, L, cl, cr: orig(l, r, W, L, {}, {})
ctrl = box(mpf('0.57'), mpf('0.5701'))
print('rules dropped (should fail):', ctrl)
raise SystemExit(0 if not bad and ctrl != 'ok' else 1)
