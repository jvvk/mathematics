"""Claude: thin.md lower bound, escape AND Esc < 2.3 (remaining orders) sweep (sharp measure, t late on both lists), checkpointed per unit.
Units: S [0,1e-6] (regular route), then [1e-6, .278]; D0 [0,1e-6], then [1e-6, .0558097]; D1 [.0558097024, .23321].
The D0/D1 switch window [.0558097, .0558097024] is handled separately (thin_switch.py).
Usage: python3 thin_lower_sweep.py [status]"""
import json, os, sys
from mpmath import mpf, mp
import thin_lower as T
import thin_kraw0 as K0
import thin_kraw as TK
import thin_escape as X
mp.dps = 45
ORD = 2.3   # remaining orders (rt3_orders.py): W/M > 2.3, so the scaled length Esc must be < 2.3
KD = mpf('0.0559')   # = thin_switch.KD
PROG = 'thin_lower.json'   # lower bound and escape per box
def units():
    out = []
    for mode, top in (('S', '0.278'), ('D0', '0.0558097')):
        out.append((mode, '0', '0.000001', 'zero'))
        edges = ['0.000001', '0.00001', '0.0001', '0.001']
        for e0, e1 in zip(edges, edges[1:]): out.append((mode, e0, e1, 'geo'))
        lo = mpf('0.001'); topm = mpf(top)
        while lo < topm:
            hi = min(lo + mpf('0.001'), topm); out.append((mode, mp.nstr(lo, 20), mp.nstr(hi, 20), 'geo')); lo = hi
    lo = mpf('0.0558097024'); topm = mpf('0.23321')
    nxt = mpf('0.056')
    out.append(('D1', mp.nstr(lo, 20), '0.056', 'geo')); lo = nxt
    while lo < topm:
        hi = min(lo + mpf('0.001'), topm); out.append(('D1', mp.nstr(lo, 20), mp.nstr(hi, 20), 'geo')); lo = hi
    return out
def run_unit(mode, a, b, kind):
    a, b = mpf(a), mpf(b)
    if kind == 'zero':
        enc = K0.enclose0(a, b, mode)
        r = 'enclosure' if enc is None else T.lower_box(a, b, mode, enc=enc, unit=True)
        if r == 'ok': r = X.escape(enc[1], mode, gpoint=enc[0])
        if r == 'ok' and not (enc[1]['Esc'] < ORD): r = 'Esc >= 2.3'
        return 1, ([] if r == 'ok' else [(float(a), float(b), r)])
    stack = []
    x = a
    while x < b:                       # initial boxes of relative width 5%
        y = min(x*mpf('1.05'), b); stack.append((x, y, 0)); x = y
    n, fails = 0, []
    while stack:
        x, y, dpt = stack.pop()
        enc = TK.enclose(x, y, mode)
        r = 'enclosure' if enc is None else T.lower_box(x, y, mode, enc=enc)
        if r == 'ok':
            # delta(A) > 0 on [W_hi, KD] by thin_switch.py (delta(W_hi) > 0, delta' > 0): relaxed there only
            X.RELAX = {'D1 delta(A)'} if (mode == 'D1' and y <= KD) else set()
            r = X.escape(enc[1], mode, gpoint=enc[0]); X.RELAX = set()
        if r == 'ok' and not (enc[1]['Esc'] < ORD): r = 'Esc >= 2.3'
        if r == 'ok': n += 1
        elif dpt < 14: m = (x + y)/2; stack += [(x, m, dpt + 1), (m, y, dpt + 1)]
        else: fails.append((float(x), float(y), r))
    return n, fails
if __name__ == '__main__':
    st = json.load(open(PROG)) if os.path.exists(PROG) else {}
    U = units()
    if sys.argv[1:2] == ['status']:
        done = [u for u in U if '|'.join(u) in st]
        print(len(done), 'of', len(U), 'units; boxes', sum(st[k][0] for k in st), '; fails', sum(len(st[k][1]) for k in st))
        for k in st:
            if st[k][1]: print('FAIL', k, st[k][1][:2])
        sys.exit()
    for u in U:
        key = '|'.join(u)
        if key in st: continue
        n, f = run_unit(*u)
        st[key] = [n, f]; json.dump(st, open(PROG, 'w'))
        print(key, n, f[:2], flush=True)
    print('TOTAL boxes', sum(v[0] for v in st.values()), 'fails', sum(len(v[1]) for v in st.values()))
