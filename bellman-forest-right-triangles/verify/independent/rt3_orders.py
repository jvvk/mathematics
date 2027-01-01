"""Claude: RT3 remaining orders (thin.md / middle.md / caps.md lower extension): direct tests only, masses p, w, A, B
at 0, pi, t, pi+t (scaled units), left down T. Cases: 0 early-early, 1 left early / right late, 2 left late / right
early (t is the first entry on each list, so 'early' = every entry early). Rows: orders.log (k in [0, .28), blocks of
.04, bound 2.3) and run3.log ([.28, .47], blocks of .005, bound 2.18), as DATA.
Arrays: closed forms in scaled normals P = (q, s^2), Q = (-q, c^2), N = (0, -1); checked against engine2's rotation
of the natural normals at sample k > 0 (natural = scaled / q). They extend continuously to k = 0, so boxes may start
at 0. Certify goal^2 |S|^2 < W^2 for every permitted interval."""
from boxes import ball
import ast, json, os
from flint import arb, ctx
from mpmath import mpf
import engine2 as E
ctx.prec = 120
def rows_from(path):
    out = {}
    for line in open(path):
        head, rest = line.split(' ', 1)
        if head.isdigit(): out[int(head)] = ast.literal_eval(rest.rsplit(']', 1)[0] + ']')
    return out
O = rows_from('../certificates/RT3/orders.log'); R3 = rows_from('../certificates/RT3/run3.log')
def arrays(k, row):
    c = 1/(1 + k*k).sqrt(); s = k*c; q = c*s
    p, w, A, B, T = row
    left = [(q*p, c*c*p), (s*B, arb(0)), (q*w, -s*s*w), (s*A, -c*A), (arb(0), -T)]
    right = [(s*B, c*B), (q*p, s*s*p), (s*A, arb(0)), (q*w, -c*c*w), (arb(0), T - p - c*B)]
    return left, right
def compare_engine(kf):
    """engine2 lists (natural normals, masses q*m, T_nat = T/q) vs the closed forms; returns max difference."""
    k = arb(kf); c = 1/(1 + k*k).sqrt(); s = k*c; q = c*s
    row = [arb(v) for v in ('0.9', '0.7', '0.4', '0.8', '0.95')]
    p, w, A, B, T = row
    atoms = [(lambda kk: arb(0), lambda kk: q*p, 'p'), (lambda kk: E.PI, lambda kk: q*w, 'w'),
             (lambda kk: kk.atan(), lambda kk: q*A, 'A'), (lambda kk: E.PI + kk.atan(), lambda kk: q*B, 'B')]
    L, R, W = E.build(k, k, atoms, [], T/q*q, {'L': [], 'R': []})   # natural down = scaled down (forces m n_nat = (q m) n_nat ... )
    # natural force = (q m) * n_nat = m * n_scaled, so vectors coincide with the scaled closed forms
    left, right = arrays(k, row)
    ang_ok = [round(e.mid_lo, 9) for e in L[:-1]] == [round(float(x.mid()), 9) for x in (k.atan(), E.PI/2, E.PI/2 + k.atan(), E.PI - k.atan())]
    d = max(abs(float((e.vec[cc] - v[cc]).mid())) for lst, ref in ((L, left), (R, right)) for e, v in zip(lst[:-1], ref[:-1]) for cc in (0, 1))
    down = abs(float((-R[-1].vec[1] - (p + c*B - T)).mid()))   # right down = total p + cB minus the left split T
    return ang_ok, d, down
def check(k, rows, goal):
    for i, row in enumerate(rows):
        row = [arb(v) for v in row]
        if any(v < 0 for v in row[:4]): return f'neg {i}'
        W = sum(row[:4], arb(0))
        for side, arr in enumerate(arrays(k, row)):
            late = (i + side == 2)
            for a in range(5):
                X = Y = arb(0)
                for b in range(a, 5):
                    X += arr[b][0]; Y += arr[b][1]
                    has_down = (b == 4)
                    if late and a == 0 and not has_down: continue        # first entry (t) late: not without down
                    if (not late) and a > 0 and has_down: continue       # t early: with down must contain it
                    if not (W*W - goal*goal*(X*X + Y*Y) > 0): return f'case {i} side {side} [{a},{b}]'
    return 'ok'
def cover(rows, goal, lo, hi, n0=8, maxd=14):
    good, bad = 0, []
    st = [(lo + (hi - lo)*i/n0, lo + (hi - lo)*(i+1)/n0, 0) for i in range(n0)]
    while st:
        k0, k1, d = st.pop()
        kb = ball(k0, k1)
        r = check(kb, rows, goal)
        if r == 'ok': good += 1
        elif d < maxd: st += [(k0, (k0+k1)/2, d+1), ((k0+k1)/2, k1, d+1)]
        else: bad.append((float(k0), float(k1), r))
    return good, bad
if __name__ == '__main__':
    for kf in ('0.05', '0.2', '0.4'): print('engine vs closed form', kf, compare_engine(kf))
    out = {}
    for j in sorted(O):
        if j >= 280: continue
        out[f'orders {j}'] = cover(O[j], arb('2.3'), mpf(j)/1000, mpf(j + 40)/1000)
    for j in sorted(R3):
        out[f'run3 {j}'] = cover(R3[j], arb('2.18'), mpf(j)/1000, min(mpf(j + 5)/1000, mpf('0.47')))
    # controls: dropping either rule must fail somewhere
    def ctl(mode):
        global check
        orig = check
        def c2(k, rows, goal):
            for i, row in enumerate(rows):
                row = [arb(v) for v in row]; W = sum(row[:4], arb(0))
                for side, arr in enumerate(arrays(k, row)):
                    late = (i + side == 2)
                    for a in range(5):
                        X = Y = arb(0)
                        for b in range(a, 5):
                            X += arr[b][0]; Y += arr[b][1]
                            if mode != 'late' and late and a == 0 and b < 4: continue
                            if mode != 'early' and (not late) and a > 0 and b == 4: continue
                            if not (W*W - goal*goal*(X*X + Y*Y) > 0): return 'fail'
            return 'ok'
        return c2(arb('0.1'), O[80], arb('2.3')), c2(arb('0.4'), R3[400], arb('2.18'))
    out['controls (drop late rule, drop early rule)'] = [ctl('late'), ctl('early')]
    print('controls', out['controls (drop late rule, drop early rule)'])
    json.dump(out, open('rt3_orders.json', 'w'), indent=0)
    bl = {kk: v for kk, v in out.items() if not kk.startswith('controls')}
    print('blocks', len(bl), 'boxes', sum(v[0] for v in bl.values()), 'fails', sum(len(v[1]) for v in bl.values()))
    print('k covered: [0, .28) by orders.log blocks', sorted(j for j in O if j < 280), '; [.28, .47] by run3.log', min(R3), '..', max(R3))
