"""Claude: RT3 slope.md remaining orders on [.51134, .5203] (direct): masses at 0, pi, t, pi+t, pi+t/2 and the left
down split, one row per case per thousandth (slope.log as DATA); common length bound .869 (> E, certified in
rt3_slope_lower: E < .869). Cases: 0 both t early; 1 left t early, right t late; 2 left t late, right t/2 early;
3 left t late, right t/2 late and t early. Engine (engine.py) builds the lists from rotations."""
from boxes import ball
import ast, json, os
from flint import arb, ctx
from mpmath import mpf
import engine as E
ctx.prec = 160
ROWS = {}
for line in open('../certificates/RT3/slope.log'):
    parts = line.split(' ', 1)
    if parts[0].isdigit(): ROWS[int(parts[0])] = ast.literal_eval(parts[1].rsplit(']', 1)[0] + ']')
ANG = [lambda k: arb(0), lambda k: E.PI, lambda k: k.atan(), lambda k: E.PI + k.atan(), lambda k: E.PI + k.atan()/2]
def conds(case, t):
    return [({'early_from': t}, {'early_from': t}), ({'early_from': t}, {'late_upto': t}),
            ({'late_upto': t}, {'early_from': t/2}), ({'late_upto': t}, {'late_upto': t/2, 'early_from': t})][case]
def check_box(k0, k1):
    j = int(mpf(k0)*1000 + mpf('1e-12')); assert mpf(k1) <= mpf(j + 1)/1000 + mpf('1e-15')
    kb = ball(k0, k1); km = arb(str((k0+k1)/2)); t = km.atan()
    for case in range(4):
        row = [arb(v) for v in ROWS[j][case]]
        if any(v < 0 for v in row): return f'neg {case}'
        atoms = [(ANG[i], (lambda k, v=row[i]: v)) for i in range(5)]
        left, right, W, st = E.build_lists(km, kb, atoms, row[5])
        if left is None: return f'build {case} {st}'
        cL, cR = conds(case, t)
        ok, why = E.certify(left, right, W, arb('0.869'), cL, cR)
        if not ok: return f'case {case} {why}'
    return 'ok'
def split(k0, k1, d=0):
    r = check_box(k0, k1)
    if r == 'ok' or d >= 8: return r if r == 'ok' else f'{r} @[{k0},{k1}]'
    mm = (k0+k1)/2; x = split(k0, mm, d+1)
    return x if x != 'ok' else split(mm, k1, d+1)
if __name__ == '__main__':
    prog = 'rt3_slope_aux.json'; st = json.load(open(prog)) if os.path.exists(prog) else {}
    k = mpf('0.51134'); bx = []
    while k < mpf('0.5203'):
        k1 = min(k + mpf('0.0001'), mpf('0.5203')); nxt = (int(k*1000 + mpf('1e-12')) + 1)/mpf(1000)
        k1 = min(k1, nxt); bx.append((k, k1)); k = k1
    for i, (a, b) in enumerate(bx):
        if str(i) in st: continue
        st[str(i)] = [str(a), str(b), split(a, b)]
    json.dump(st, open(prog, 'w'))
    bad = [v for v in st.values() if v[2] != 'ok']
    print('TOTAL', len(st), 'fails', len(bad), bad[:4])
