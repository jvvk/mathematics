"""Claude: middle.md sweep, checkpointed per unit: on each k-box the enclosure (mid_kraw), the lower bound
(mid_lower), the escape (mid_escape) and Esc < 2.18 (remaining orders, rt3_orders.py on [.28, .47]; 2.3 below .28).
Mode ranges are Codex's run3/extend/fill ranges; the transition windows between them are handled by mid_switch.py.
Usage: python3 mid_sweep.py [status]"""
import json, os, sys
from mpmath import mpf, mp
import mid_cons as MC, mid_kraw as MK, mid_lower as ML, mid_escape as MX
mp.dps = 45
PROG = 'mid_sweep.json'
ORD = 2.18


TAU = mpf('5e-8')          # each mode stops TAU short of a transition window; mid_switch.py covers the rest
LO_WIN, HI_WIN = (1, 2, 3, 5, 6, 7), (0, 1, 2, 4, 5, 6)


def units():
    out = []
    for m, (lo, hi) in MC.RANGES.items():
        a, b = mpf(lo) + (TAU if m in LO_WIN else 0), mpf(hi) - (TAU if m in HI_WIN else 0)
        x = a
        while x < b:
            y = min(x + mpf('0.001'), b); out.append((m, mp.nstr(x, 20), mp.nstr(y, 20))); x = y
    return out


def box(m, x, y):
    enc = MK.enclose(x, y, m)
    if enc is None: return 'enclosure'
    r = ML.lower_box(x, y, m, enc=enc)
    if r != 'ok': return 'lower ' + r
    r = MX.escape(enc[1], m, enc[0])
    if r != 'ok': return 'escape ' + r
    r = MX.pieces(enc[1], m)
    if r != 'ok': return r
    if not (enc[1]['Esc'] < ORD): return 'Esc >= 2.18'
    return 'ok'


def run_unit(m, a, b):
    a, b = mpf(a), mpf(b)
    w0 = mpf('0.00001') if m == 7 else mpf('0.00005')
    stack, x = [], a
    while x < b:
        y = min(x + w0, b); stack.append((x, y, 0)); x = y
    n, fails = 0, []
    while stack:
        x, y, dpt = stack.pop()
        r = box(m, x, y)
        if r == 'ok': n += 1
        elif dpt < 16: mm = (x + y) / 2; stack += [(x, mm, dpt + 1), (mm, y, dpt + 1)]
        else:
            fails.append((float(x), float(y), r))
            if len(fails) >= 20: return n, fails + [('unit aborted', 0, '')]
    return n, fails


if __name__ == '__main__':
    st = json.load(open(PROG)) if os.path.exists(PROG) else {}
    U = units()
    if sys.argv[1:2] == ['status']:
        done = [u for u in U if '|'.join(map(str, u)) in st]
        print(len(done), 'of', len(U), 'units; boxes', sum(v[0] for v in st.values()), '; fails', sum(len(v[1]) for v in st.values()))
        for kk, v in st.items():
            if v[1]: print('FAIL', kk, v[1][:2])
        sys.exit()
    for u in U:
        key = '|'.join(map(str, u))
        if key in st: continue
        n, f = run_unit(*u)
        st[key] = [n, f]; json.dump(st, open(PROG, 'w'))
        print(key, n, f[:2], flush=True)
    print('TOTAL boxes', sum(v[0] for v in st.values()), 'fails', sum(len(v[1]) for v in st.values()))
