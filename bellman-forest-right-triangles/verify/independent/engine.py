"""Claude's generic certificate engine for the right-triangle Bellman lower bounds (independent of all Codex code).

Theory (re-derived in COLDCHECK.md section 0): for a test measure mu on rotations u with total mass W, each rotated
normal n_u (n in P=(1,k), Q=(-1,r), N=(0,-R), rotation clockwise) times its mass is assigned by local angle:
left side (x<0): phi = theta - pi/2; right side (x>0): phi = pi/2 - theta (theta = direction angle).
Up (phi=0) goes to V and drops out; down (phi=pi) is split: left share T given, right gets the rest.
Coordinates are outward horizontal, vertical up. For every interval of consecutive local angles permitted by the
early/late rules, |sum| <= M gives length >= W/M. Here we certify |S|^2 * Lhi^2 < W^2 (strict) for atom measures.

Early/late per side: late_upto=x means every angle <= x is late (interval without down must avoid them);
early_from=x means every angle >= x is early (interval with down must contain them)."""
from __future__ import annotations
from flint import arb, ctx
ctx.prec = 160
PI = arb.pi()
EPS_EQ = arb('1e-30')

def rot(v, u):
    """clockwise rotation by u"""
    cu, su = u.cos(), u.sin()
    return (v[0]*cu + v[1]*su, -v[0]*su + v[1]*cu)

def normals(k):
    r = 1/k; R = r + k
    return [(arb(1), k), (arb(-1), r), (arb(0), -R)]

def classify(vec):
    """side and local angle (from up, through that side) of a vector (arb pair); branch-cut free on each side."""
    x, y = vec
    if x > 0:
        return 'R', arb.atan2(x, y)
    if x < 0:
        return 'L', arb.atan2(-x, y)
    return '?', None

def build_lists(k_mid, k_box, atoms, T_left):
    """atoms: list of (u_fn, mass_fn) where u_fn(k)->arb angle and mass_fn(k)->arb mass.
    Ordering/side decided at k_mid (high precision point), values on k_box.
    Returns left, right lists of (phi_box, vec_box) sorted by phi, with down appended, and W, plus status."""
    sides = {'L': [], 'R': []}
    down_total = arb(0)
    W = arb(0)
    for u_fn, m_fn in atoms:
        m_box = m_fn(k_box)
        W += m_box
        for idx in range(3):
            vm = rot(normals(k_mid)[idx], u_fn(k_mid))       # point evaluation for structure
            vb = rot(normals(k_box)[idx], u_fn(k_box))
            vb = (vb[0]*m_box, vb[1]*m_box)
            xm = vm[0]
            if abs(float(xm.mid())) < 1e-30 and xm.rad() < 1e-25:  # structurally vertical
                if float(vm[1].mid()) > 0:
                    continue                                # up -> V
                down_total += -vb[1]                         # magnitude (vb[1] <= 0)
                continue
            side, phi_m = classify(vm)
            if side == '?':
                return None, None, None, 'side-undetermined'
            _, phi_b = classify((rot(normals(k_box)[idx], u_fn(k_box))))
            if _ != side:
                return None, None, None, 'side-uncertified'
            sides[side].append((float(phi_m.mid()), phi_m, phi_b, vb))
    out = {}
    for side in ('L', 'R'):
        lst = sorted(sides[side], key=lambda e: e[0])
        merged = []
        for e in lst:
            if merged and abs(e[0] - merged[-1][0]) < 1e-25 and abs(e[1] - merged[-1][1]) < EPS_EQ:
                pm, pmb, pbb, vv = merged[-1]
                merged[-1] = (pm, pmb, pbb, (vv[0] + e[3][0], vv[1] + e[3][1]))
            else:
                if merged and not (e[2] - merged[-1][2] > 0):
                    return None, None, None, 'order-uncertified'
                merged.append(e)
        out[side] = merged
    dl = (PI, PI, PI, (arb(0), -T_left))
    dr = (PI, PI, PI, (arb(0), -(down_total - T_left)))
    return out['L'] + [dl], out['R'] + [dr], W, 'ok' if True else ''

def permitted(lst, i, j, early_from=None, late_upto=None, kmid_thr=None):
    n = len(lst)
    has_down = (j == n)
    if has_down:
        if early_from is not None:
            # must include every element with phi >= early_from (decided at midpoint structure)
            first_early = next((m for m in range(n) if lst[m][1].mid() >= early_from - arb('1e-25')), n - 1)
            return i <= first_early
        return True
    if late_upto is not None:
        return all(lst[m][1].mid() > late_upto + arb('1e-25') for m in range(i, j))
    return True

def certify(left, right, W, Lhi, condL, condR):
    """condL/condR: dict(early_from=arb or None, late_upto=arb or None) evaluated at k_mid.
    Threshold comparisons at the midpoint must be certified away from equality unless structurally equal;
    we require |phi - thr| > 1e-20 or < 1e-30 (structural)."""
    worst = None
    for lst, cond in ((left, condL), (right, condR)):
        for e in lst:
            for thr in (cond.get('early_from'), cond.get('late_upto')):
                if thr is None: continue
                dlt = abs(float((e[1] - thr).mid()))
                if 1e-30 < dlt < 1e-6:
                    # angle near threshold but not structurally equal: ordering vs threshold must hold on the box
                    if not ((e[2] - thr) > 0 or (e[2] - thr) < 0):
                        return False, 'threshold-uncertified'
        n = len(lst)
        for i in range(n):
            sx, sy = arb(0), arb(0)
            for j in range(i + 1, n + 1):
                sx += lst[j-1][3][0]; sy += lst[j-1][3][1]
                if not permitted(lst, i, j, cond.get('early_from'), cond.get('late_upto')):
                    continue
                lhs = (sx*sx + sy*sy)*Lhi*Lhi
                if not (W*W - lhs > 0):
                    return False, ('fail', i, j, float(lhs.mid()), float((W*W).mid()))
    return True, 'ok'
