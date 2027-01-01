"""Claude: thin.md sharp measure (t late on both lists) in engine2, own code.
Engine units: natural normals (1,k), (-1,r), (0,-R) = scaled normals / q, so masses are q * (scaled masses) and the
prefix-sum vectors equal the scaled vectors; |S| <= 1 certifies length >= W (real units) with W = q * E_scaled.
Measure (thin.md 'Sharp projection proof'):
  S : p at 0, density 1 on M rows u = pi + v (v in [d,a]) and L rows u = pi - v (v in [a,b]); the mirror of each
      (mirrored system at -u) with the same mass; exact down split equally.
  D : p at 0, j at pi + t, density 1 on M (pi + [d,a]), 1/c on N' (t + [a,b]), 1/c on U (t - [H,A], D0 only),
      1 on L (pi - [A,B]); exact down split Z (left), rest (right)."""

from flint import arb, ctx
from mpmath import mp, mpf

import engine2 as E

ctx.prec = 160


def measure(k, g, mode, ex):
    """atoms and bands as engine2 expects; g: dict of arb quantities at k (functions ignore the k argument)."""
    q, t, c = g["q"], g["t"], g["c"]
    d, a, b = g["d"], g["a"], g["b"]
    C = lambda v: lambda kk, v=v: v
    atoms, bands = [], []
    if mode == "S":
        for mir, sg in ((False, 1), (True, -1)):
            atoms.append((C(arb(0)), C(q * g["p"]), "p0", (), mir))
            if sg == 1:
                bands.append((C(E.PI + d), C(E.PI + a), C(q), "M", mir))
                bands.append((C(E.PI - b), C(E.PI - a), C(q), "L", mir))
            else:
                bands.append((C(-E.PI - a), C(-E.PI - d), C(q), "M", mir))
                bands.append((C(-E.PI + a), C(-E.PI + b), C(q), "L", mir))
        return atoms, bands
    H, A, B = g["H"], g["A"], g["B"]
    atoms.append((C(arb(0)), C(q * g["p"]), "p0"))
    atoms.append((C(E.PI + t), C(q * g["j"]), "j"))
    bands.append((C(E.PI + d), C(E.PI + a), C(q), "M"))
    bands.append((C(t + a), C(t + b), C(q / c), "Np"))
    if mode == "D0":
        bands.append((C(t - A), C(t - H), C(q / c), "U"))
    bands.append((C(E.PI - B), C(E.PI - A), C(q), "L"))
    return atoms, bands


def point_quantities(kk, mode):
    """arb values at a point k from the mpmath root (for exploration; boxes use Krawczyk enclosures)."""
    from thin_cons import residual
    from thin_run import root

    x = root(kk, mode, lo="0.50", hi="0.62", n=120)[0]
    F, Esc, gg, ex = residual(mpf(kk), x, mode)
    A_ = lambda v: arb(mp.nstr(v, 45))
    g = dict(
        q=A_(gg["q"]), t=A_(gg["t"]), c=A_(gg["c"]), s=A_(gg["s"]), x=A_(x), Esc=A_(Esc)
    )
    g["d"], g["a"], g["b"] = [A_(v) for v in gg["angR"]]
    g["p"] = A_(ex["p"])
    if mode != "S":
        g["j"] = A_(ex["j"])
        g["Z"] = A_(ex["Z"])
        g["H"], g["A"], g["B"] = A_(ex["H"]), A_(ex["A"]), A_(ex["B"])
    return g


def lists(kk, mode, g=None):
    g = g or point_quantities(kk, mode)
    k = arb(str(kk))
    atoms, bands = measure(k, g, mode, None)
    thr = {"L": [(g["t"], g["t"])], "R": [(g["t"], g["t"])]}
    L0, R0, W = E.build(k, k, atoms, bands, arb(0), thr)
    down = -R0[-1].vec[1]
    left = down / 2 if mode == "S" else g["Z"]
    L, R, W = E.build(k, k, atoms, bands, left, thr)
    return L, R, W, down, g


def scan(kk, mode, tol=1e-9):
    """all permitted intervals with |S| > 1 - tol (late both), as (side, i, j, norm, tags)."""
    L, R, W, down, g = lists(kk, mode)
    out = []
    for side, lst in (("L", L), ("R", R)):
        n = len(lst)
        for i in range(n):
            for j in range(i, n):
                has_down = j == n - 1
                if not has_down and any(
                    "LATE" in lst[m].tags
                    or lst[m].mid_hi <= float(g["t"].mid()) + 1e-20
                    for m in range(i, j + 1)
                ):
                    continue
                if i == j:
                    S = lst[i].vec
                else:
                    S = [
                        sum((lst[m].vec[cc] for m in range(i, j + 1)), arb(0))
                        for cc in (0, 1)
                    ]
                nr = float((S[0] ** 2 + S[1] ** 2).sqrt().mid())
                if nr > 1 - tol:
                    out.append((side, i, j, nr, [sorted(lst[m].tags) for m in (i, j)]))
    return out, (L, R, W, down, g)


LHI = 1   # control: a stronger claim |S| * LHI < 1 on the strictly tested intervals must fail somewhere

MAIN = {('S', 'L'): ({"MN'"}, {'LN'}), ('S', 'R'): ({'MN'}, {"LN'"}),
        ('D0', 'L'): ({'UQ'}, {'LN'}), ('D1', 'L'): ({'LN'},), ('D0', 'R'): ({'MN'}, {'NpQ'}), ('D1', 'R'): ({'MN'}, {'NpQ'})}
AFTER = {('S', 'L'): 'p0', ('S', 'R'): 'p0', ('D0', 'L'): 'j', ('D1', 'L'): 'j', ('D0', 'R'): 'p0', ('D1', 'R'): 'p0'}


def roles(mode, side, lst):
    """index of each role: 'first' (the t atom), 'up' (preceding upward band elements), 'main', 'after', 'downs', 'down'."""
    main_tags = [set(m) for m in MAIN[(mode, side)]]
    idx_main = [i for i, e in enumerate(lst) if set(e.tags) - {'LATE', 'EARLY'} in main_tags]
    assert idx_main, 'no main rows'
    assert idx_main == list(range(idx_main[0], idx_main[-1] + 1)), 'main rows not contiguous'
    i_after = idx_main[-1] + 1
    assert AFTER[(mode, side)] in lst[i_after].tags and lst[i_after].kind == 'atom', 'after-atom misplaced'
    return dict(first=0, up=list(range(1, idx_main[0])), main=idx_main, after=i_after,
                downs=list(range(i_after + 1, len(lst) - 1)), down=len(lst) - 1)


def tight_skip(mode, side, lst):
    r = roles(mode, side, lst)
    def f(i, j, l, has_down):
        return has_down and (i in r['main'] or i == r['after'])
    return f, r


# ---------------- box version
WINDOW = False   # True only inside the D0/D1 switch window (A >= H then by the switch argument)
import thin_kraw as TK
_PROOF = {}
def proof_tags(mode):
    if mode not in _PROOF:
        import thin_identities as TI
        _PROOF[mode] = TI.prove(mode, {'S': '0.1', 'D0': '0.03', 'D1': '0.1'}[mode])
    return _PROOF[mode]

def measure_box(mode, gm, gb, km):
    P = lambda nm: (lambda kk, nm=nm: gm[nm] if kk is km else gb[nm])
    q, t, c = P('q'), P('t'), P('c')
    atoms, bands = [], []
    f = lambda fn: fn
    if mode == 'S':
        for mir, sg in ((False, 1), (True, -1)):
            atoms.append((lambda kk: arb(0), lambda kk: q(kk)*P('p')(kk), 'p0', (), mir))
            if sg == 1:
                bands.append((lambda kk: E.PI + P('d')(kk), lambda kk: E.PI + P('a')(kk), q, 'M', mir))
                bands.append((lambda kk: E.PI - P('b')(kk), lambda kk: E.PI - P('a')(kk), q, 'L', mir))
            else:
                bands.append((lambda kk: -E.PI - P('a')(kk), lambda kk: -E.PI - P('d')(kk), q, 'M', mir))
                bands.append((lambda kk: -E.PI + P('a')(kk), lambda kk: -E.PI + P('b')(kk), q, 'L', mir))
        return atoms, bands
    atoms.append((lambda kk: arb(0), lambda kk: q(kk)*P('p')(kk), 'p0'))
    atoms.append((lambda kk: E.PI + t(kk), lambda kk: q(kk)*P('j')(kk), 'j'))
    bands.append((lambda kk: E.PI + P('d')(kk), lambda kk: E.PI + P('a')(kk), q, 'M'))
    bands.append((lambda kk: t(kk) + P('a')(kk), lambda kk: t(kk) + P('b')(kk), lambda kk: q(kk)/c(kk), 'Np'))
    if mode == 'D0': bands.append((lambda kk: t(kk) - P('A')(kk), lambda kk: t(kk) - P('H')(kk), lambda kk: q(kk)/c(kk), 'U'))
    bands.append((lambda kk: E.PI - P('B')(kk), lambda kk: E.PI - P('A')(kk), q, 'L'))
    return atoms, bands

# up band: tag and magnitude per unit local angle (density x |scaled normal|): M-P: 1 * s; U-P: (1/c) * s = k
UP_RHO = {('S', 'L'): ('MP', lambda g: g['s']), ('S', 'R'): ("MP'", lambda g: g['s']),
          ('D0', 'L'): ('MP', lambda g: g['s']), ('D1', 'L'): ('MP', lambda g: g['s']),
          ('D0', 'R'): ('UP', lambda g: g['k'])}
def strip(tags): return sorted(tg.replace("'", '') for tg in tags if tg not in ('LATE', 'EARLY'))

def lower_box(k0, k1, mode, enc=None, unit=False, lists_out=None):
    enc = enc if enc is not None else TK.enclose(k0, k1, mode)
    if enc is None: return 'enclosure'
    gm, gb = enc; km, kb = gm['k'], gb['k']
    if unit:
        saved = E.normals; E.normals = unit_normals
        try: return _lower_core(mode, gm, gb, km, kb, unit, lists_out)
        finally: E.normals = saved
    return _lower_core(mode, gm, gb, km, kb, unit, lists_out)

def _lower_core(mode, gm, gb, km, kb, unit, lists_out):
    if not (gb['p'] > 0 and (mode == 'S' or (gb['j'] > 0 and gb['Z'] > 0))): return 'mass sign'
    # D0: the U band [t - A, t - H] must have nonnegative width (A >= H; fails beyond the switch k_f)
    if mode == 'D0' and not WINDOW and not (gb['A'] - gb['H'] >= 0): return 'A<H'
    if unit: atoms, bands, explicit = measure_unit(mode, gm, gb, km)
    else: (atoms, bands), explicit = measure_box(mode, gm, gb, km), ()
    thr = {'L': [(gm['t'], gb['t'])], 'R': [(gm['t'], gb['t'])]}
    try:
        L0, R0, W0 = E.build(km, kb, atoms, bands, arb(0), thr, explicit=explicit)
        down = -R0[-1].vec[1]
        left = down/2 if mode == 'S' else gb['Z']
        if mode != 'S' and not (down - left > 0): return 'down split'
        L, R, W = E.build(km, kb, atoms, bands, left, thr, explicit=explicit)
    except ValueError as e:
        return f'build {e}'
    if lists_out is not None: lists_out.extend([L, R])
    if not unit and not (W - gb['q']*gb['Esc']).contains(0): return 'W mismatch'
    pt = proof_tags(mode)
    for side, lst in (('L', L), ('R', R)):
        try: r = roles(mode, side, lst)
        except AssertionError as e: return f'roles {side} {e}'
        # the suffix from the after-atom must be exactly the element set of the symbolic identity
        suf = sorted(sum((strip(lst[m].tags) for m in range(r['after'], r['down'])), []))
        norm = lambda x: (lambda y: y[:-1] if y.startswith(('p0', 'j')) else y)(x.replace("'", ''))
        want = sorted(norm(x) for x in pt[side][0])
        if suf != want: return f'suffix set {side} {suf} vs {want}'
        # upward-band suffixes: M_up <= 2 min_w (-u0 . n_w), u0 = suffix from the main start (unit by identity)
        if r['up']:
            # u0 = e at the main-start local angle phi_ms (identity); partial up band of span u = chord 2 rho sin(u/2)
            # at angle w_hi - u/2; |u0 + b| <= 1 iff rho sin(u/2) <= sin(theta0 + u/2), theta0 = phi_ms - w_hi;
            # sufficient: rho <= 1, theta0 >= 0, theta0 + span/2 <= pi/2 (sine increasing, sin(u/2) >= rho sin(u/2))
            tag, rho = UP_RHO[(mode, side)]
            if [strip(lst[m].tags) for m in r['up']] != [[tag.replace("'", '')]]*len(r['up']): return f'up tags {side}'
            w_lo, w_hi = lst[r['up'][0]].phi_lo, lst[r['up'][-1]].phi_hi
            phi_ms = lst[r['main'][0]].phi_lo; th0 = phi_ms - w_hi
            if not (rho(gb) <= 1 and th0 >= 0 and th0 + (w_hi - w_lo)/2 <= E.PI/2): return f'up bound {side}'
        # suffixes starting after the after-atom: sign pattern x >= 0, y <= 0 of every later element (local angle in
        # [pi/2, pi]); then each such suffix lies coordinatewise between 0 and V' = (after-suffix) - (after-atom), with
        # V' = e_B - j(s,0) on the D left (inside the unit box quadrant of e_B) and e_b - p(q,s^2) otherwise,
        # |V'|^2 = 1 + s p (s p - 2 cos(b + t)) <= 1 iff s p <= 2 cos(b + t).
        for m in range(r['after'] + 1, r['down']):
            if not (lst[m].phi_lo >= E.PI/2 and lst[m].phi_hi <= E.PI): return f'down signs {side} {m}'
        if not (mode != 'S' and side == 'L'):
            if not (gb['s']*gb['p'] <= 2*(gb['b'] + gb['t']).cos()): return f'Vprime {side}'
        else:
            jv = lst[r['after']].vec
            # j at pi + t with the P normal: rot((q, s^2), pi + t) = -(s, 0) exactly (horizontal), so y = 0 analytically
            # x = s j with s >= 0 (k >= 0) and j > 0 (certified above): x >= 0 analytically
            if not (jv[1].contains(0) and gb['j'] > 0): return f'j atom {side} {jv[0].str(5)} {jv[1].str(5)}'
        skip = lambda i, j, l, has_down, r=r: has_down and (i in r['main'] or i >= r['after'] or i in r['up'])
        ok, why, _ = E.check(lst, arb(1), arb(LHI), late_upto=gm['t'], skip_family=False, skip=skip)
        if not ok: return f'late {side} {why}'
    return 'ok'


# ---------------- unit-normal mode (regular at k = 0): each test split per normal, weight |scaled normal| in {s, c, 1}
def unit_normals(k):
    c = 1/(1 + k*k).sqrt(); s_ = k*c
    return [(c, s_), (-s_, c), (arb(0), arb(-1)), (-c, s_), (s_, c), (arb(0), arb(-1))]

def scaled_tests(mode, P):
    """tests in scaled units: (kind, u0 fn, u1 fn or None, mass/density fn, tag, mirror)."""
    t = P('t'); c = P('c'); one = lambda kk: arb(1)
    T = []
    if mode == 'S':
        for mir, sg in ((False, 1), (True, -1)):
            T.append(('atom', lambda kk: arb(0), None, P('p'), 'p0', mir))
            if sg == 1:
                T.append(('band', lambda kk: E.PI + P('d')(kk), lambda kk: E.PI + P('a')(kk), one, 'M', mir))
                T.append(('band', lambda kk: E.PI - P('b')(kk), lambda kk: E.PI - P('a')(kk), one, 'L', mir))
            else:
                T.append(('band', lambda kk: -E.PI - P('a')(kk), lambda kk: -E.PI - P('d')(kk), one, 'M', mir))
                T.append(('band', lambda kk: -E.PI + P('a')(kk), lambda kk: -E.PI + P('b')(kk), one, 'L', mir))
        return T
    T.append(('atom', lambda kk: arb(0), None, P('p'), 'p0', False))
    T.append(('atom', lambda kk: E.PI + t(kk), None, P('j'), 'j', False))
    T.append(('band', lambda kk: E.PI + P('d')(kk), lambda kk: E.PI + P('a')(kk), one, 'M', False))
    T.append(('band', lambda kk: t(kk) + P('a')(kk), lambda kk: t(kk) + P('b')(kk), lambda kk: 1/c(kk), 'Np', False))
    if mode == 'D0':
        T.append(('band', lambda kk: t(kk) - P('A')(kk), lambda kk: t(kk) - P('H')(kk), lambda kk: 1/c(kk), 'U', False))
    T.append(('band', lambda kk: E.PI - P('B')(kk), lambda kk: E.PI - P('A')(kk), one, 'L', False))
    return T


def measure_unit(mode, gm, gb, km):
    """unit normals; each test split per normal with weight |scaled normal| (s, c, 1); scaled masses throughout."""
    P = lambda nm: (lambda kk, nm=nm: gm[nm] if kk is km else gb[nm])
    wts = [P('s'), P('c'), lambda kk: arb(1)]
    atoms, bands, explicit = [], [], []
    # first elements (local angle t) are vertical at k = 0; for k > 0 their side is fixed analytically:
    # p0 with Q: (-s, c) -> L;  p0 mirrored with Q': (s, c) -> R;  j at pi + t with N: (s, c) -> R.
    FIRST = {('p0', 1, False): 'L', ('p0', 1, True): 'R', ('j', 2, False): 'R'}
    for kind_, u0, u1, m, tag, mir in scaled_tests(mode, P):
        for i in range(3):
            skip = tuple(x for x in range(3) if x != i)
            if kind_ == 'atom':
                if (tag, i, mir) in FIRST:
                    mb = m(gb['k'])*wts[i](gb['k'])
                    explicit.append(E.Elem('atom', FIRST[(tag, i, mir)], gb['t'], gb['t'], (gb['s']*mb, gb['c']*mb), [tag],
                                           float(gm['t'].mid()), float(gm['t'].mid())))
                    continue
                atoms.append((u0, (lambda kk, m=m, i=i: m(kk)*wts[i](kk)), tag, skip, mir))
            else:
                bands.append((u0, u1, (lambda kk, m=m, i=i: m(kk)*wts[i](kk)), tag, mir, skip))
    return atoms, bands, explicit
