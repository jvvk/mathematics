"""Claude: RT3 high.md lower bound for both, .9695 <= k <= 1, E = (1 + k^2/9)^(-1/2). Own code (engine2 Elem lists;
arrays verified against the engine's rotated normals to 1e-48). near.json used as DATA (bilinear masses).
Certify |S| * E < M (mass) for every permitted interval, on (k, f) boxes."""
from boxes import ball
import ast, json, math, os, sys
from itertools import product
from flint import arb, ctx
from mpmath import mpf
import engine2 as E
import rt3_high_poly as POLY
ctx.prec = 160
NJ = json.load(open('../certificates/RT3/near.json'))
def el(side, phi, vec, tags): return E.Elem('atom', side, phi, phi, vec, tags, float(phi.mid()), float(phi.mid()))
def remaining_lists(k, f, p, w, z, u, T, h):
    eta = f.atan(); t = k.atan(); r = 1/k; R = r + k; W = w + z
    A = (R*f, R); B = (1 + k*f, f - k); C = (1 - r*f, -r - f)
    sc = lambda m, v: (m*v[0], m*v[1])
    L = [el('L', eta, sc(w, A), {'w', 'LATE'}), el('L', eta, sc(z, A), {'z', 'EARLY'}), el('L', t, sc(h, (1, r)), {'h'}),
         el('L', E.PI/2 - t, sc(p, (1, k)), {'p'}), el('L', E.PI/2 + t - eta, sc(u, B), {'u'}),
         el('L', E.PI - t + eta, sc(W, C), {'W'}), el('L', E.PI, (arb(0), -T), {'down'})]
    Rl = [el('R', eta, sc(u, A), {'u', 'LATE'}), el('R', t, sc(p, (1, r)), {'p'}), el('R', E.PI/2 - t, sc(h, (1, k)), {'h'}),
          el('R', E.PI/2 + t - eta, sc(W, B), {'W'}), el('R', E.PI - t + eta, sc(u, C), {'u'}),
          el('R', E.PI, (arb(0), T - R*(p + h)), {'down'})]
    M = p + h + (u + W)*(1 + f*f).sqrt()
    return L, Rl, M
def drop_zero(lst, zero):  # delete entries whose mass is identically zero (h = u = 0 in the small-f case)
    return [e for e in lst if not (e.tags & zero)]
def certify(L, Rl, M, k, skip=None):
    Ek = 1/(1 + k*k/9).sqrt()
    for side, lst in (('L', L), ('R', Rl)):
        ok, why, _ = E.check(lst, M, Ek, skip_family=False, skip=(lambda i, j, l, hd, s=side: skip(s, i, j)) if skip else None)
        if not ok: return f'{side} {why}'
    return 'ok'
# ---------------- far case: f* = .13 late on both sides
def far_box(k0, k1):
    k = ball(k0, k1); km = arb(str((k0+k1)/2)); fs = arb('0.13')
    Pf = lambda kk: (1/kk + kk)**2 - 2 + (1/kk - kk)*fs; m2 = (1 + fs*fs).sqrt()
    if not (Pf(k) > 0): return 'P<=0'
    atoms = [(lambda kk: arb(0), Pf, 'P'), (lambda kk: arb(0), Pf, 'P', (), True),
             (lambda kk: E.PI + fs.atan(), lambda kk: m2, 'm'), (lambda kk: -(E.PI + fs.atan()), lambda kk: m2, 'm', (), True)]
    # analytic order: t <= pi/2 - t for k <= 1 (equal at k = 1; consecutive equal angles: either order is conservative)
    hint = lambda side, pr, e: pr.tags == {'P'} and e.tags == {'P'}
    L0, R0, M = E.build(km, k, atoms, [], arb(0), {'L': [], 'R': []}, order_hint=hint); down = -R0[-1].vec[1]
    L, Rl, M = E.build(km, k, atoms, [], down/2, {'L': [], 'R': []}, order_hint=hint)
    Ek = 1/(1 + k*k/9).sqrt()
    for side, lst in (('L', L), ('R', Rl)):
        ok, why, _ = E.check(lst, M, Ek, late_upto=fs.atan() + arb('1e-12'), skip_family=False)   # element at atan f* exactly (float tie)
        if not ok: return f'far {side} {why}'
    return 'ok'
# ---------------- small f in [0, .02]: explicit masses; five tight families by the identity |S|^2 = 1 + a^2 at f = 0
SMALL_SKIP = {('L', 2, 3), ('L', 0, 4), ('R', 0, 2), ('L', 1, 3), ('L', 1, 4), ('R', 0, 1), ('R', 1, 2)}
def small_masses(k, f):
    r = 1/k; R = r + k; a = k/3; p0 = 4*k/(3*R); w0 = p0/2
    p = p0 - f; w = w0 - 11*f/20; W = 1 - p; z = W - w; T = 2*a + 11*f/10
    return p, w, z, arb(0), T, arb(0)
def small_box(k0, k1, f0, f1):
    k = ball(k0, k1); f = ball(f0, f1)
    p, w, z, u, T, h = small_masses(k, f)
    # z = (1 - 2k/R) + 31 f/20 >= 0 by hand (2k/R <= 1 iff k <= 1); w, p certified
    if not (w >= 0 and p >= 0): return 'neg mass'
    L, Rl, M = remaining_lists(k, f, p, w, z, u, T, h)
    L, Rl = drop_zero(L, {'h', 'u'}), drop_zero(Rl, {'h', 'u'})
    if not ([sorted(e.tags - {'LATE', 'EARLY'}) for e in L] == [['w'], ['z'], ['p'], ['W'], ['down']] and
            [sorted(e.tags - {'LATE', 'EARLY'}) for e in Rl] == [['p'], ['W'], ['down']]): return 'structure'
    return certify(L, Rl, M, k, skip=lambda s, i, j: (s, i, j) in SMALL_SKIP)
# ---------------- middle f in [.02, .13]: near.json corners, bilinear masses, order p, w, z, u, T, h
def corner(kk, ff): return NJ.get(f'{kk},{ff}')
def middle_box(K0, F0, a, b, k0, k1, f0, f1):
    """rectangle [K0, K0+a] x [F0, F0+b] (millionths), masses bilinear in its corners; sub-box [k0,k1] x [f0,f1]."""
    V = [[corner(K0 + i*a, F0 + j*b) for j in range(2)] for i in range(2)]
    k = ball(k0, k1); f = ball(f0, f1)
    lam = (k*10**6 - K0)/a; mu = (f*10**6 - F0)/b
    # bilinear interpolation in the dependency-free form V00 + lam D1 + mu D2 + lam mu D12
    ms = [arb(V[0][0][n]) + lam*(V[1][0][n] - V[0][0][n]) + mu*(V[0][1][n] - V[0][0][n])
          + lam*mu*(V[1][1][n] - V[1][0][n] - V[0][1][n] + V[0][0][n]) for n in range(6)]
    if any(m < 0 for m in ms if not m.contains(0)): return 'neg'
    ms = [m.union(arb(0)) if m.contains(0) and m.mid() < 1e-3 else m for m in ms]  # (never triggers on these data)
    p, w, z, u, T, h = ms
    L, Rl, M = remaining_lists(k, f, p, w, z, u, T, h)
    # intervals the box test cannot resolve (dependency: margin ~1e-4) go to the exact polynomial certificate
    skips = set()
    while True:
        r = certify(L, Rl, M, k, skip=lambda s, i, j: (s, i, j) in skips)
        if r == 'ok': return 'ok'
        side, why = r.split(' ', 1); i, j = ast.literal_eval(why)[:2]
        if (side, i, j) in skips or not (p + h >= 0 and u + w + z >= 0): return r
        if not POLY.certify_interval(K0, F0, a, b, side, i, j, k0, k1, f0, f1): return r
        skips.add((side, i, j))
def leaves():
    """rectangles whose four corners are in near.json, from the root by quadrisection (same tree as the data)."""
    out = []
    def rec(K, F, a, b):
        kids = [(K + i*a//2, F + j*b//2, a//2, b//2) for i, j in product(range(2), repeat=2)]
        has_kids = all(corner(*c) is not None for kk in kids for c in [(kk[0] + i*kk[2], kk[1] + j*kk[3]) for i in range(2) for j in range(2)])
        if has_kids: [rec(*kk) for kk in kids]
        else: out.append((K, F, a, b))
    rec(969500, 20000, 30720, 110592)
    return out
def adapt(fn, k0, k1, f0, f1, depth=0, maxd=7):
    r = fn(k0, k1, f0, f1)
    if r == 'ok': return 1, []
    if depth >= maxd: return 0, [(float(k0), float(k1), float(f0), float(f1), r)]
    km, fm = (k0+k1)/2, (f0+f1)/2; n, bad = 0, []
    for a in ((k0, km), (km, k1)):
        for b in ((f0, fm), (fm, f1)):
            x, y = adapt(fn, a[0], a[1], b[0], b[1], depth+1, maxd); n += x; bad += y
    return n, bad
if __name__ == '__main__':
    prog = 'rt3_high_lower.json'; st = json.load(open(prog)) if os.path.exists(prog) else {}
    if 'far' not in st:
        n, bad = 0, []
        st_ = [(mpf('0.9695') + mpf('0.0005')*i, min(mpf('0.9695') + mpf('0.0005')*(i+1), mpf(1)), 0) for i in range(61)]
        while st_:
            k0, k1, d = st_.pop(); r = far_box(k0, k1)
            if r == 'ok': n += 1
            elif d < 8: st_ += [(k0, (k0+k1)/2, d+1), ((k0+k1)/2, k1, d+1)]
            else: bad.append((float(k0), r))
        st['far'] = [n, bad]; json.dump(st, open(prog, 'w')); print('far', n, bad[:3], flush=True)
    if 'small' not in st:
        tot, bad = 0, []
        for i in range(16):
            k0 = mpf('0.9695') + (1 - mpf('0.9695'))*i/16; k1 = mpf('0.9695') + (1 - mpf('0.9695'))*(i+1)/16
            for j in range(4):
                x, y = adapt(small_box, k0, k1, mpf('0.005')*j, mpf('0.005')*(j+1), maxd=5); tot += x; bad += y
        st['small'] = [tot, bad]; json.dump(st, open(prog, 'w')); print('small', tot, bad[:3], flush=True)
    lv = leaves(); print('near.json leaves', len(lv), flush=True)
    for idx, (K, F, a, b) in enumerate(lv):
        key = f'mid {K},{F},{a},{b}'
        if key in st: continue
        hi_k = min(K + a, 1000000)
        if K >= 1000000: st[key] = [0, 'beyond k=1']; continue
        fn = lambda k0, k1, f0, f1: middle_box(K, F, a, b, k0, k1, f0, f1)
        n, bad = adapt(fn, mpf(K)/10**6, mpf(hi_k)/10**6, mpf(F)/10**6, mpf(F + b)/10**6, maxd=10)
        st[key] = [n, bad]; json.dump(st, open(prog, 'w'))
        print(idx, key, n, bad[:2], flush=True)
    mids = [v for kk, v in st.items() if kk.startswith('mid')]
    print('TOTAL far', st['far'][0], 'small', st['small'][0], 'middle boxes', sum(v[0] for v in mids),
          'fails', len(st['far'][1]) + len(st['small'][1]) + sum(len(v[1]) for v in mids if isinstance(v[1], list)))
