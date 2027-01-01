"""Claude's engine v2: atoms AND bands of rotation tests (independent of all Codex code).

A band is density rho on rotations u in [x0, x1]; each normal n gives a band of vectors rho*rot(n,u) whose local
angle moves linearly in u (slope +1 on the right, -1 on the left). Bands are split at the early/late thresholds
and until each outward component of the integrand has constant sign; then a partial band at either end of an
interval contributes a sum in the box [0, full] componentwise (valid: integral of a constant-sign function over a
sub-interval lies between 0 and the full integral). Intervals containing both tagged atoms 'p' and 'q' on a side are
excluded here (tight families, handled by the analytic argument plus separate inequalities)."""
from __future__ import annotations
from flint import arb, ctx
ctx.prec = 160
PI = arb.pi()
STRUCT = 1e-25
RELAXED = []   # (side, endpoint phi) where an endpoint touching vertical was accepted on analytic grounds

def rot(v, u):
    cu, su = u.cos(), u.sin()
    return (v[0]*cu + v[1]*su, -v[0]*su + v[1]*cu)
def normals(k):
    """indices 0-2: the direct system P, Q, N; 3-5: its mirror in the vertical axis (reflections allowed)."""
    r = 1/k; R = r + k
    return [(arb(1), k), (arb(-1), r), (arb(0), -R), (arb(-1), k), (arb(1), r), (arb(0), -R)]
def side_phi(x, y):
    if x > 0: return 'R', arb.atan2(x, y)
    if x < 0: return 'L', arb.atan2(-x, y)
    return None, None
def outward(side, v): return (-v[0], v[1]) if side == 'L' else v
def hull0(a):  # box [min(0,a), max(0,a)]
    lo = min(0.0, 0.0); 
    return arb(0).union(a)

class Elem:
    def __init__(s, kind, side, phi_lo, phi_hi, vec, tags, mid_lo, mid_hi):
        s.kind, s.side, s.phi_lo, s.phi_hi, s.vec, s.tags, s.mid_lo, s.mid_hi = kind, side, phi_lo, phi_hi, vec, set(tags), mid_lo, mid_hi
    custom = None
    def box(s):
        if s.custom is not None: return s.custom
        return (s.vec[0].union(arb(0)), s.vec[1].union(arb(0))) if s.kind == 'band' else s.vec

def band_integral(n, x0, x1, rho):
    nx, ny = n
    dS = x1.sin() - x0.sin(); dC = x1.cos() - x0.cos()
    return (rho*(nx*dS - ny*dC), rho*(nx*dC + ny*dS))

def make_band_elems(k_mid, k_box, nidx, x0f, x1f, rhof, tags, thresholds, depth=0):
    """returns list of Elem or raises ValueError. x0f, x1f: functions k->arb (u-range), rhof: k->arb density."""
    out = []
    n_m, n_b = normals(k_mid)[nidx], normals(k_box)[nidx]
    x0m, x1m, x0b, x1b = x0f(k_mid), x1f(k_mid), x0f(k_box), x1f(k_box)
    if float((x1m - x0m).mid()) <= 1e-30:
        return out                                        # empty band
    # side and phi at both ends (midpoint structure)
    s0, p0 = side_phi(*rot(n_m, x0m)); s1, p1 = side_phi(*rot(n_m, x1m))
    if s0 is None or s0 != s1: raise ValueError('band crosses up/down')
    side = s0
    # phi(u) = c + sgn*u ; sgn = +1 right, -1 left
    sgn = 1 if side == 'R' else -1
    # split at thresholds (phi values at midpoint and box)
    for thr_m, thr_b in thresholds.get(side, []):
        um = (thr_m - p0)*sgn + x0m      # u where phi = thr at midpoint
        if float((um - x0m).mid()) > 1e-20 and float((x1m - um).mid()) > 1e-20:
            ub_f = lambda k, thr=thr_b, x0f=x0f, nidx=nidx: None
            # box version of the split point: thr_b and p0 on the box
            sb, p0b = side_phi(*rot(n_b, x0b))
            ubx = (thr_b - p0b)*sgn + x0b
            left_part = make_band_elems(k_mid, k_box, nidx, x0f, (lambda k, um=um, ubx=ubx: um if k is k_mid else ubx), rhof, tags, thresholds, depth+1)
            right_part = make_band_elems(k_mid, k_box, nidx, (lambda k, um=um, ubx=ubx: um if k is k_mid else ubx), x1f, rhof, tags, thresholds, depth+1)
            return left_part + right_part
    # constant sign of outward integrand components over the u-ball
    ub = x0b.union(x1b)
    vu = outward(side, rot(n_b, ub))
    if not ((vu[0] > 0 or vu[0] < 0) and (vu[1] > 0 or vu[1] < 0)):
        if depth > 12:
            # sound fallback: |partial component| <= rho*|n|*(x1-x0)
            sb0, pb0 = side_phi(*rot(n_b, x0b)); sb1, pb1 = side_phi(*rot(n_b, x1b))
            for sbx, pmid in ((sb0, p0), (sb1, p1)):
                if sbx != side:
                    pm_ = float(pmid.mid())
                    if min(abs(pm_), abs(pm_ - 3.141592653589793)) < 1e-4: RELAXED.append((side, pm_, sorted(tags)))
                    else: raise ValueError('band side uncertified')
            if sb0 is None: pb0 = p0
            if sb1 is None: pb1 = p1
            vec = outward(side, band_integral(n_b, x0b, x1b, rhof(k_box)))
            Mb = rhof(k_box)*(n_b[0]*n_b[0] + n_b[1]*n_b[1]).sqrt()*(x1b - x0b)
            sym = arb(0, Mb.upper())
            bx = tuple((vec[c].union(arb(0)) if (vu[c] > 0 or vu[c] < 0) else sym) for c in (0, 1))
            lo, hi = (pb0, pb1) if sgn == 1 else (pb1, pb0)
            mlo, mhi = (float(p0.mid()), float(p1.mid())) if sgn == 1 else (float(p1.mid()), float(p0.mid()))
            el = Elem('band', side, lo, hi, vec, tags, mlo, mhi); el.custom = bx
            return [el]
        um = (x0m + x1m)/2; ubx = (x0b + x1b)/2
        mf = lambda k, um=um, ubx=ubx: um if k is k_mid else ubx
        return (make_band_elems(k_mid, k_box, nidx, x0f, mf, rhof, tags, thresholds, depth+1) +
                make_band_elems(k_mid, k_box, nidx, mf, x1f, rhof, tags, thresholds, depth+1))
    sb0, pb0 = side_phi(*rot(n_b, x0b)); sb1, pb1 = side_phi(*rot(n_b, x1b))
    for sbx, pmid in ((sb0, p0), (sb1, p1)):
        if sbx != side:
            pm_ = float(pmid.mid())
            if min(abs(pm_), abs(pm_ - 3.141592653589793)) < 1e-4:
                RELAXED.append((side, pm_, sorted(tags)))
            else:
                raise ValueError('band side uncertified')
    if sb0 is None: pb0 = p0
    if sb1 is None: pb1 = p1
    vec = outward(side, band_integral(n_b, x0b, x1b, rhof(k_box)))
    lo, hi = (pb0, pb1) if sgn == 1 else (pb1, pb0)
    mlo, mhi = (float(p0.mid()), float(p1.mid())) if sgn == 1 else (float(p1.mid()), float(p0.mid()))
    out.append(Elem('band', side, lo, hi, vec, tags, mlo, mhi))
    return out

def build(k_mid, k_box, atoms, bands, T_left, thresholds, explicit=(), order_hint=None):
    """atoms: (u_f, m_f, tag); bands: (x0_f, x1_f, rho_f, tag). Functions take k (k_mid or k_box object).
    thresholds: {'L': [(thr_mid, thr_box), ...], 'R': [...]} used for splitting bands."""
    el = {'L': [], 'R': []}; down = arb(0); W = arb(0)
    for at in atoms:
        u_f, m_f, tag = at[:3]; skip = at[3] if len(at) > 3 else (); mir = 3 if (len(at) > 4 and at[4]) else 0
        m_b = m_f(k_box); W += m_b
        for i in range(mir, mir + 3):
            if i - mir in skip: continue
            vm = rot(normals(k_mid)[i], u_f(k_mid)); vb = rot(normals(k_box)[i], u_f(k_box))
            if abs(float(vm[0].mid())) < 1e-30:
                if float(vm[1].mid()) < 0: down += -vb[1]*m_b
                continue
            s, pm = side_phi(*vm); sb, pb = side_phi(*vb)
            if s is None or sb != s: raise ValueError('atom side uncertified')
            el[s].append(Elem('atom', s, pb, pb, outward(s, (vb[0]*m_b, vb[1]*m_b)), [tag], float(pm.mid()), float(pm.mid())))
    for bd in bands:
        x0f, x1f, rhof, tag = bd[:4]; mir = 3 if (len(bd) > 4 and bd[4]) else 0
        skipb = bd[5] if len(bd) > 5 else ()          # normals (0..2) to leave out (per-normal weights, thin k -> 0)
        W += rhof(k_box)*(x1f(k_box) - x0f(k_box))
        for i in range(mir, mir + 3):
            if i - mir in skipb: continue
            # vertical-at-end bands are not expected; make_band_elems raises if crossing
            for e in make_band_elems(k_mid, k_box, i, x0f, x1f, rhof, [tag + 'PQN'[i % 3] + ("'" if mir else '')], thresholds):
                el[e.side].append(e)
    for e in explicit:
        el[e.side].append(e)
    lists = {}
    for s in ('L', 'R'):
        lst = sorted(el[s], key=lambda e: (e.mid_lo, e.mid_hi))
        merged = []
        for e in lst:
            if merged:
                pr = merged[-1]
                if e.kind == 'atom' and pr.kind == 'atom' and abs(e.mid_lo - pr.mid_lo) < STRUCT:
                    pr.vec = (pr.vec[0] + e.vec[0], pr.vec[1] + e.vec[1]); pr.tags |= e.tags; continue
                if order_hint is not None and order_hint(s, pr, e):
                    merged.append(e); continue
                if not (abs(e.mid_lo - pr.mid_hi) < STRUCT or (e.phi_lo - pr.phi_hi) > 0):
                    if e.kind in ('atom', 'band', 'xatom') and pr.kind in ('atom', 'band', 'xatom'):
                        # order ambiguous: merge; partial sums of the pair in either order lie in hull0(A)+hull0(B)
                        bx = (pr.box()[0].union(arb(0)) + e.box()[0].union(arb(0)), pr.box()[1].union(arb(0)) + e.box()[1].union(arb(0)))
                        pr.vec = (pr.vec[0] + e.vec[0], pr.vec[1] + e.vec[1]); pr.tags |= e.tags
                        pr.kind = 'band'; pr.custom = bx; pr.phi_hi = pr.phi_hi.union(e.phi_hi); pr.mid_hi = max(pr.mid_hi, e.mid_hi)
                        continue
                    raise ValueError(f'order uncertified {s} {pr.mid_hi} {e.mid_lo}')
            merged.append(e)
        lists[s] = merged
    lists['L'].append(Elem('atom', 'L', PI, PI, (arb(0), -T_left), ['down'], 3.2, 3.2))
    lists['R'].append(Elem('atom', 'R', PI, PI, (arb(0), -(down - T_left)), ['down'], 3.2, 3.2))
    return lists['L'], lists['R'], W

def check(lst, W, Lhi, early_from=None, late_upto=None, skip_family=True, skip=None):
    """certify |S|^2 Lhi^2 < W^2 for all permitted intervals except the p&q family. Returns (ok, info, families)."""
    n = len(lst)
    def is_early(e): return 'EARLY' in e.tags or (early_from is not None and 'LATE' not in e.tags and e.mid_lo >= float(early_from.mid()) - 1e-20)
    def is_late(e): return 'LATE' in e.tags or (late_upto is not None and 'EARLY' not in e.tags and e.mid_hi <= float(late_upto.mid()) + 1e-20)
    first_early = next((m for m in range(n) if is_early(lst[m])), n - 1)
    any_early = any(is_early(lst[m]) for m in range(n - 1))
    fams = 0
    for i in range(n):
        for j in range(i, n):
            has_down = (j == n - 1)
            if has_down:
                if any_early and i > first_early: continue
            elif any(is_late(lst[m]) for m in range(i, j + 1)): continue
            tags = set().union(*(lst[m].tags for m in range(i, j + 1)))
            if skip_family and 'p' in tags and 'q' in tags:
                fams += 1; continue
            if skip is not None and skip(i, j, lst, has_down):
                fams += 1; continue
            if i == j:
                S = lst[i].box()
            else:
                full_start = has_down and any_early and i == first_early
                a = lst[i].vec if (full_start or lst[i].kind == 'atom') else lst[i].box()
                b = lst[j].box() if lst[j].kind == 'band' else lst[j].vec
                S = (a[0] + b[0], a[1] + b[1])
                for m in range(i + 1, j):
                    S = (S[0] + lst[m].vec[0], S[1] + lst[m].vec[1])
            if not (W*W - (S[0]*S[0] + S[1]*S[1])*Lhi*Lhi > 0):
                return False, (i, j, n, [sorted(lst[m].tags) for m in (i, j)]), fams
    return True, 'ok', fams
