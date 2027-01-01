"""Claude: rigorous escape of RT2's asymmetric path on [.5203, .5586] (beyond k_c the polygonal path is the answer).
G(u) >= f(u) for any fixed triple of path points; f is a sinusoid; on a rotation interval shorter than pi with f >= 1
at both ends, f >= 1 throughout. Tight angles (u = 0, pi+t, and t+[alpha,beta]) are exact identities, checked to 1e-40."""
import json, os
from flint import arb, ctx
from mpmath import mpf
import rt2_asym as AS
ctx.prec = 160
PI = arb.pi()
def rot(v, u):
    cu, su = u.cos(), u.sin(); return (v[0]*cu + v[1]*su, -v[0]*su + v[1]*cu)
def geometry(kb, P):
    k = kb; r = 1/k; R = r + k; t = k.atan(); s = P['s']
    x = P['h']*P['G']/P['g']
    O = (arb(0), arb(0)); V = (x, P['h']); T = (x + P['y']*P['L'], P['h'] - P['y']*P['l']); E = (x + P['D'], arb(0))
    cen = (E[0] - P['D'] - k*P['h'], P['h'] - k*P['D'])
    U = lambda v: (cen[0] + s*v.sin(), cen[1] + s*v.cos())
    pts = {'O': O, 'V': V, 'T': T, 'Ua': U(P['alp']), 'Ub': U(P['bet']), 'E': E}
    N3 = [(arb(1), k), (arb(-1), r), (arb(0), -R)]
    return pts, N3, t, cen, U
def f_val(N3, pts, tri, u):
    return sum((rot(N3[i], u)[0]*pts[tri[i]][0] + rot(N3[i], u)[1]*pts[tri[i]][1] for i in range(3)), arb(0))
def ang(v):   # direction angle of a vector
    return arb.atan2(v[1], v[0])
def check_box(k0, k1, nsub=48):
    kb, K = AS.krawczyk(k0, k1)
    if K is None: return 'krawczyk'
    km = (mpf(k0)+mpf(k1))/2
    C, tests, P = AS.derived(kb, K)
    pts, N3, t, cen, U = geometry(kb, P)
    alp, bet = P['alp'], P['bet']
    tight = {'0': (arb(0), ('T', 'V', 'E')), 'pi+t': (PI + t, ('O', 'E', 'T')),
             't+a': (t + alp, ('E', 'Ua', 'V')), 't+b': (t + bet, ('E', 'Ub', 'V'))}
    # structural ties (same projection exactly): bottom edge O,E for a vertical normal; tangent segment ends
    ties = {'0': [{'T'}, {'V'}, {'O', 'E'}], 'pi+t': [{'O'}, {'E', 'O'}, {'T'}],
            't+a': [{'E'}, {'Ua', 'T'}, {'V'}], 't+b': [{'E'}, {'Ub', 'E'}, {'V'}]}
    def is_tight_triple(tag, tri):
        tl = ties[tag]
        return all(tri[i] in tl[i] for i in range(3))
    # rotation partition: tight angles + uniform grid, refined adaptively; the N-arc interval [t+a, t+b] is exact
    def ok_interval(u0, u1, tag0, tag1, depth=0):
        if not ((u1 - u0) < PI): return False
        um = (u0 + u1)/2
        # triple: argmax over finite vertex set at midpoint (midpoint values compared by mid)
        tri = []
        for i in range(3):
            n = rot(N3[i], um)
            best = max(pts, key=lambda nm: float((n[0]*pts[nm][0] + n[1]*pts[nm][1]).mid()))
            tri.append(best)
        tri = tuple(tri)
        def end_ok(u, tag):
            if tag is not None and is_tight_triple(tag, tri): return True    # exact identity (incl. ties)
            return bool(f_val(N3, pts, tri, u) - 1 > 0)
        if end_ok(u0, tag0) and end_ok(u1, tag1): return True
        # try the tight triple when adjacent to a tight angle
        for tg in (tag0, tag1):
            if tg is not None:
                tt = tight[tg][1]
                e0 = (tag0 == tg) or bool(f_val(N3, pts, tt, u0) - 1 > 0)
                e1 = (tag1 == tg) or bool(f_val(N3, pts, tt, u1) - 1 > 0)
                if e0 and e1: return True
        if depth > 10: return False
        return ok_interval(u0, um, tag0, None, depth+1) and ok_interval(um, u1, None, tag1, depth+1)
    # build ordered breakpoints on [0, 2pi): 0, grid, t+a, t+b, pi+t
    marks = [(arb(0), '0'), (t + alp, 't+a'), (t + bet, 't+b'), (PI + t, 'pi+t'), (2*PI, '0')]
    marks.sort(key=lambda m: float(m[0].mid()))
    for (u0, g0), (u1, g1) in zip(marks, marks[1:]):
        if g0 == 't+a' and g1 == 't+b': continue                     # exact by identity (E, U(u-t), V)
        n = max(1, int(float(((u1 - u0)/(2*PI)).mid())*nsub))
        grid = [u0 + (u1 - u0)*i/n for i in range(n + 1)]
        for i in range(n):
            if not ok_interval(grid[i], grid[i+1], g0 if i == 0 else None, g1 if i == n - 1 else None):
                return f'fail near u={float(grid[i].mid()):.4f}..{float(grid[i+1].mid()):.4f}'
    return 'ok'
def identities(kf):
    kb = arb(repr(kf)); z = AS.point_solve(kf); K = [arb(str(v)) for v in z]
    C, tests, P = AS.derived(kb, K)
    pts, N3, t, cen, U = geometry(kb, P)
    res = [f_val(N3, pts, ('T', 'V', 'E'), arb(0)) - 1, f_val(N3, pts, ('O', 'E', 'T'), PI + t) - 1,
           f_val(N3, pts, ('T', 'V', 'O'), arb(0)) - 1, f_val(N3, pts, ('O', 'O', 'T'), PI + t) - 1,
           f_val(N3, pts, ('E', 'T', 'V'), t + P['alp']) - 1, f_val(N3, pts, ('E', 'E', 'V'), t + P['bet']) - 1]
    for frac in ('0', '0.3', '0.7', '1'):
        v = P['alp'] + (P['bet'] - P['alp'])*arb(frac); pts['Uv'] = U(v)
        res.append(f_val(N3, pts, ('E', 'Uv', 'V'), t + v) - 1)
    return max(abs(float(x.mid())) for x in res)
if __name__ == '__main__':
    for kf in [0.5203, 0.54, 0.5586]: print('tight identities', kf, '%.1e' % identities(kf))
    prog = 'rt2_asym_escape.json'; st = json.load(open(prog)) if os.path.exists(prog) else {}
    def split(k0, k1, d=0):
        r = check_box(k0, k1)
        if r == 'ok' or d >= 6: return r if r == 'ok' else f'{r} @[{k0},{k1}]'
        mm = (k0+k1)/2; x = split(k0, mm, d+1)
        return x if x != 'ok' else split(mm, k1, d+1)
    k = mpf('0.5203'); bx = []
    while k < mpf('0.5586'): bx.append((k, min(k + mpf('0.0001'), mpf('0.5586')))); k = bx[-1][1]
    for i, (a, b) in enumerate(bx):
        if str(i) in st: continue
        st[str(i)] = [str(a), str(b), split(a, b)]
        if i % 50 == 0: json.dump(st, open(prog, 'w')); print(f'{len(st)}/{len(bx)} fails={sum(v[2] != "ok" for v in st.values())}', flush=True)
    json.dump(st, open(prog, 'w'))
    bad = [v for v in st.values() if v[2] != 'ok']
    print('TOTAL', len(st), 'fails', len(bad), bad[:4])
