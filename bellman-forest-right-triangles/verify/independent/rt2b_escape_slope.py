"""Claude: rigorous escape of the RT2-both SLOPING symmetric path (both.md extension, d >= 0). The path is symmetric in the
vertical axis, so escaping the direct system suffices. G(u) >= f(u) for any fixed triple of path points; f is a
sinusoid; on a rotation interval shorter than pi with f >= 1 at both ends, f >= 1 throughout. Tight: u = 0, pi+t
and t+[a,b] (exact identities, checked to 1e-40)."""
import json, os, sys
from flint import arb, ctx
from mpmath import mpf, mp
import rt2b_slope as KR
ctx.prec = 160
PI = arb.pi()
def rot(v, u):
    cu, su = u.cos(), u.sin(); return (v[0]*cu + v[1]*su, -v[0]*su + v[1]*cu)
def geometry(kb, P):
    k = kb; r = 1/k; R = r + k; t = k.atan(); s = P['s']; x, h, w, D, X, H = P['x'], P['h'], P['w'], P['D'], P['X'], P['H']
    E = (x + w, arb(0)); cen = (E[0] - D - k*H, H - k*D)
    U = lambda v: (cen[0] + s*v.sin(), cen[1] + s*v.cos())
    pts = {'El': (-E[0], arb(0)), 'Tl': (-x, h), 'T': (x, h), 'Xl': (-X, H), 'Xr': (X, H), 'E': E,
           'Ua': U(P['a']), 'Ub': U(P['b'])}
    pts['Ua_'] = (-pts['Ua'][0], pts['Ua'][1]); pts['Ub_'] = (-pts['Ub'][0], pts['Ub'][1])
    for f in ('0.25', '0.5', '0.75'):
        q = U(P['a'] + (P['b'] - P['a'])*arb(f)); pts['U' + f] = q; pts['U' + f + '_'] = (-q[0], q[1])
    N3 = [(arb(1), k), (arb(-1), r), (arb(0), -R)]
    return pts, N3, t, cen, U
def f_val(N3, pts, tri, u):
    return sum((rot(N3[i], u)[0]*pts[tri[i]][0] + rot(N3[i], u)[1]*pts[tri[i]][1] for i in range(3)), arb(0))
def check_box(k0, k1, nsub=48):
    kb, K = KR.krawczyk(k0, k1)
    if K is None: return 'krawczyk'
    P = KR.derived(kb, K)
    if not P['acute']: return 'acute'
    pts, N3, t, cen, U = geometry(kb, P)
    alp, bet = P['a'], P['b']
    tight = {'0': (arb(0), ('Xr', 'Tl', 'E')), 'pi+t': (PI + t, ('El', 'E', 'T')),
             't+a': (t + alp, ('E', 'Ua', 'Xl')), 't+b': (t + bet, ('E', 'Ub', 'Xl'))}
    # structural ties (equal projections exactly): bottom edge El,E for vertical normals; tangent segment ends
    ties = {'0': [{'Xr'}, {'Tl'}, {'El', 'E'}], 'pi+t': [{'El'}, {'E', 'El'}, {'T'}],
            't+a': [{'E'}, {'Ua', 'Xr'}, {'Xl'}], 't+b': [{'E'}, {'Ub', 'E'}, {'Xl'}]}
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
    kb = arb(str(kf)); K = [arb(mp.nstr(v, 45)) for v in KR.point(mpf(kf))]
    P = KR.derived(kb, K); pts, N3, t, cen, U = geometry(kb, P)
    res = [f_val(N3, pts, ('Xr', 'Tl', 'E'), arb(0)) - 1, f_val(N3, pts, ('Xr', 'Tl', 'El'), arb(0)) - 1,
           f_val(N3, pts, ('El', 'E', 'T'), PI + t) - 1, f_val(N3, pts, ('El', 'El', 'T'), PI + t) - 1,
           f_val(N3, pts, ('E', 'Xr', 'Xl'), t + P['a']) - 1, f_val(N3, pts, ('E', 'E', 'Xl'), t + P['b']) - 1]
    for frac in ('0', '0.1', '0.3', '0.5', '0.7', '0.9', '1'):
        v = P['a'] + (P['b'] - P['a'])*arb(frac); pts['Uv'] = U(v)
        res.append(f_val(N3, pts, ('E', 'Uv', 'Xl'), t + v) - 1)
    return max(abs(float(x.mid())) for x in res)
if __name__ == '__main__':
    lo, hi = mpf(sys.argv[1]), mpf(sys.argv[2]); prog = sys.argv[3]
    for kf in ('0.46822', '0.48', '0.49', '0.4964'): print('tight identities', kf, '%.1e' % identities(kf))
    st = json.load(open(prog)) if os.path.exists(prog) else {}
    def split(k0, k1, d=0):
        r = check_box(k0, k1)
        if r == 'ok' or d >= 5: return r if r == 'ok' else f'{r} @[{k0},{k1}]'
        mm = (k0+k1)/2; x = split(k0, mm, d+1)
        return x if x != 'ok' else split(mm, k1, d+1)
    k = lo; bx = []
    while k < hi: bx.append((k, min(k + mpf('0.0001'), hi))); k = bx[-1][1]
    for i, (a, b) in enumerate(bx):
        if str(i) in st: continue
        st[str(i)] = [str(a), str(b), split(a, b)]
        if i % 50 == 0: json.dump(st, open(prog, 'w')); print(f'{len(st)}/{len(bx)} fails={sum(v[2] != "ok" for v in st.values())}', flush=True)
    json.dump(st, open(prog, 'w'))
    bad = [v for v in st.values() if v[2] != 'ok']
    print('TOTAL', len(st), 'fails', len(bad), bad[:4])
