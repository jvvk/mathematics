"""Claude: symbolic side lists of the middle.md sharp measure (both t late) and proofs of its tight suffixes, own code.
Measure (middle.md 'Sharp forces'): p at u = 0, J at u = t + pi/2; unit density on M rows u = pi + v (v in [d, a],
modes 0-2; [d, b] modes 3-4; [d, j] mode 5) and L rows u = pi - v (v in [a, b], modes 0-2); density 1/c on the
Q-arc rows u = t + v (v in [a, b], modes 5-7); every test also mirrored (mirrored normals at -u). Exact down split
equally. Scaled normals P = (q, s^2), Q = (-q, c^2), N = (0, -1); mirrored (-q, s^2), (q, c^2), N.
Elements are classified (side, local angle) at a numeric root and sorted; suffix sums are then exact sympy
expressions. A suffix is TIGHT when it equals a unit vector identically, modulo the mode's equations (definitions of
p, J substituted; the remaining equations enter with constant multipliers)."""

import itertools

import sympy as sp
from mpmath import mp, mpf

t, d, a, b, j, g = sp.symbols("t d a b j g", real=True)
s, c = sp.sin(t), sp.cos(t)
q = s * c
k = s / c
S_, C_ = sp.sin, sp.cos
NRM = {
    "P": (q, s**2),
    "Q": (-q, c**2),
    "N": (0, -1),
    "P'": (-q, s**2),
    "Q'": (q, c**2),
    "N'": (0, -1),
}


def rot(v, u):
    return (v[0] * C_(u) + v[1] * S_(u), -v[0] * S_(u) + v[1] * C_(u))


def band_int(v, u0, u1, rho):
    F = lambda u: (v[0] * S_(u) - v[1] * C_(u), v[0] * C_(u) + v[1] * S_(u))
    return tuple(rho * (F(u1)[i] - F(u0)[i]) for i in (0, 1))


def defs(m):
    """p, J (and the angle a in 6-7) as expressions; list of equations (each = 0 at the root)."""
    if m <= 4:
        aa = b if m >= 3 else a
        io = 1 if m == 4 else 0
        U = C_(d - t) - C_(aa - t)
        V = S_(aa - t) - S_(d - t)
        Y = c * U + C_(aa + 2 * t) - C_(b + 2 * t)
        p = (S_(aa) - c * V + io * s * U) / c**2
        J = (C_(b) - q * p - Y - io * s * V) / (2 * c)
        K = 2 * C_(b + t) - s * p
        eqs = {
            0: [J],
            1: [J, J - K],
            2: [J - K],
            3: [J - K],
            4: [C_(g) - c * J - c * U, S_(g) - p - s * J - c * V],
        }[m]
        return dict(p=p, J=J, a=aa, U=U, V=V, K=K), eqs
    if m in (6, 7):
        dd = d if m == 6 else 2 * t
        p = S_(dd) / c**2
        J = (C_(b) - k * (S_(b) - S_(a))) / c
        eqs = [C_(a) - (C_(dd) - q * p) / 2, p + s * J + k * (C_(a) - C_(b)) - S_(b)]
        return dict(p=p, J=J, a=a, d=dd), eqs
    U = C_(d - t) - C_(j - t)
    V = S_(j - t) - S_(d - t)
    p = (S_(j) - c * V + s * U) / c**2
    J = (C_(b) - k * (S_(b) - S_(a)) - c * U) / c
    eqs = [
        p + s * J + k * (C_(a) - C_(b)) + c * V - S_(b),
        q * p + 2 * C_(a) + s * V - C_(j) - c * U,
    ]
    return dict(p=p, J=J, a=a, U=U, V=V), eqs


def tests(m):
    D, _ = defs(m)
    p, J = D["p"], D["J"]
    dd = D.get("d", d)
    T = [("atom", "p0", 0, None, p), ("atom", "J", t + sp.pi / 2, None, J)]
    if m <= 2:
        T += [
            ("band", "M", sp.pi + dd, sp.pi + a, 1),
            ("band", "L", sp.pi - b, sp.pi - a, 1),
        ]
    elif m <= 4:
        T += [("band", "M", sp.pi + dd, sp.pi + b, 1)]
    elif m == 5:
        T += [
            ("band", "M", sp.pi + dd, sp.pi + j, 1),
            ("band", "A", t + a, t + b, 1 / c),
        ]
    else:
        T += [("band", "A", t + a, t + b, 1 / c)]
    return T


def elements(m):
    out = []
    for kind, tag, u0, u1, mass in tests(m):
        for mir in (False, True):
            for nn in ("P", "Q", "N"):
                key = nn + ("'" if mir else "")
                v = NRM[key]
                uu0, uu1 = (-u0, None) if kind == "atom" else (-u1, -u0)
                if not mir:
                    uu0, uu1 = u0, u1
                vec = (
                    tuple(mass * z for z in rot(v, uu0))
                    if kind == "atom"
                    else band_int(v, uu0, uu1, mass)
                )
                out.append(
                    dict(
                        kind=kind,
                        tag=tag + key,
                        vec=vec,
                        u0=uu0,
                        u1=uu1,
                        v=v,
                        mass=mass,
                    )
                )
    return out


def classify(m, sub):
    """(element, side or 'down', local angle lo, hi) at the numeric point."""
    rows = []
    for e in elements(m):

        def loc(u):
            x, y = [sp.N(w.subs(sub), 40) for w in rot(e["v"], u)]
            return x, y

        if e["kind"] == "atom":
            x, y = loc(e["u0"])
            if abs(x) < 1e-30:
                rows.append((e, "down", None, None))
                continue
            side = "R" if x > 0 else "L"
            ph = float(sp.atan2(x if side == "R" else -x, y))
            rows.append((e, side, ph, ph))
            continue
        phs, sides = [], set()
        for u in (e["u0"], e["u1"], (e["u0"] + e["u1"]) / 2):
            x, y = loc(u)
            assert abs(x) > 1e-20, ("band touches vertical", e["tag"])
            sd = "R" if x > 0 else "L"
            sides.add(sd)
            phs.append(float(sp.atan2(x if sd == "R" else -x, y)))
        assert len(sides) == 1, ("band crosses", e["tag"])
        if (
            float(
                sp.N(e["mass"].subs(sub) if hasattr(e["mass"], "subs") else e["mass"])
            )
            == 0
        ):
            continue
        rows.append((e, sides.pop(), min(phs[:2]), max(phs[:2])))
    return rows


def side_list(m, side, sub):
    rows = [r for r in classify(m, sub) if r[1] == side]
    rows.sort(key=lambda r: (r[2], r[3]))
    # merge atoms at the same local angle (equal numerically; the merge is exact if the angles agree symbolically)
    out = []
    for e, sd, lo, hi in rows:
        vx, vy = e["vec"]
        vec = ((-vx if side == "L" else vx), vy)
        if (
            out
            and e["kind"] == "atom"
            and out[-1]["kind"] == "atom"
            and abs(out[-1]["lo"] - lo) < 1e-12
        ):
            o = out[-1]
            o["vec"] = (o["vec"][0] + vec[0], o["vec"][1] + vec[1])
            o["tags"].append(e["tag"])
            continue
        out.append(dict(kind=e["kind"], tags=[e["tag"]], vec=vec, lo=lo, hi=hi, e=e))
    down_tot = sum(
        (-r[0]["vec"][1] for r in classify(m, sub) if r[1] == "down"), sp.Integer(0)
    )
    out.append(
        dict(
            kind="down",
            tags=["down"],
            vec=(sp.Integer(0), -down_tot / 2),
            lo=float(sp.pi),
            hi=float(sp.pi),
            e=None,
        )
    )
    return out


def numeric_point(m, kk):
    import mid_kraw as MK

    MK.HINT.clear()
    z = MK.point(mpf(kk), m)
    names = [str(v) for v in MK.compiled(m)["Z"]]
    F = lambda v: sp.Float(mp.nstr(v, 50), 50)
    from mpmath import atan

    sub = {t: F(atan(mpf(kk)))}
    for nm, v in zip(names, z):
        if nm in ("b", "d", "a", "j", "g"):
            sub[sp.Symbol(nm, real=True)] = F(v)
    if m in (6, 7):  # a from cos a = (cos d - q p)/2
        D, _ = defs(m)
        dd = D["d"].subs(sub) if m == 7 else sub[d]
        pp = sp.sin(dd) / sp.cos(sub[t]) ** 2
        sub[a] = sp.acos((sp.cos(dd) - sp.sin(sub[t]) * sp.cos(sub[t]) * pp) / 2)
    if m >= 3 and m <= 4:
        sub[a] = sub[b]
    return sub


LAMS = [0, 1, -1, 2, -2, sp.Rational(1, 2), -sp.Rational(1, 2)]


def reduce_zero(expr, eqs, sub):
    """expr == sum lam_i eq_i identically for constant lam_i from LAMS times simple factors; returns the multipliers."""
    facs = [1, c, 1 / c, s, 1 / s, k, 1 / k, c**2, s**2, q]
    cands = [sp.Integer(0)] + [lm * f for lm in LAMS[1:] for f in facs]
    for combo in itertools.product(cands, repeat=len(eqs)):
        r = expr - sum((lm * e for lm, e in zip(combo, eqs)), sp.Integer(0))
        if abs(sp.N(r.subs(perturb(sub)), 30)) > 1e-12:   # must vanish off the root too (an identity)
            continue
        if sp.simplify(sp.expand_trig(sp.expand(r))) == 0:
            return combo
    return None


def perturb(sub):
    return {
        kk: v + sp.Float("0.0137") * (i + 1) for i, (kk, v) in enumerate(sub.items())
    }


def tight(m, kk, verbose=False):
    """for each side: list of (index, target angle name or None, multipliers) of suffixes proved to be unit vectors."""
    sub = numeric_point(m, kk)
    D, eqs = defs(m)
    out = {}
    angs = dict(
        b=b,
        d=D.get("d", d),
        a=D["a"],
        j=j,
        g=g if m == 4 else sp.pi - 2 * t - b,
        e=sp.pi / 2 - t,
        zero=sp.Integer(0),
    )
    angs = {nm: v for nm, v in angs.items() if sp.sympify(v).free_symbols <= set(sub)}
    for side in ("L", "R"):
        lst = side_list(m, side, sub)
        res = []
        for i in range(len(lst)):
            Sx = sum((e["vec"][0] for e in lst[i:]), sp.Integer(0))
            Sy = sum((e["vec"][1] for e in lst[i:]), sp.Integer(0))
            nrm = sp.N(sp.sqrt(Sx**2 + Sy**2).subs(sub), 30)
            hit = None
            if abs(nrm - 1) < 1e-20:
                for nm, ang in angs.items():
                    if (
                        abs(sp.N((Sx - C_(ang)).subs(sub), 30)) < 1e-20
                        and abs(sp.N((Sy + S_(ang)).subs(sub), 30)) < 1e-20
                    ):
                        lx = reduce_zero(Sx - C_(ang), eqs, sub)
                        ly = reduce_zero(Sy + S_(ang), eqs, sub)
                        hit = (nm, lx, ly)
                        break
                if hit is None:
                    hit = ("?", None, None)
            res.append((i, [e["tags"] for e in [lst[i]]][0], float(nrm), hit))
        out[side] = (lst, res)
        if verbose:
            for r in res:
                print(m, side, r)
    return out


if __name__ == "__main__":
    import sys

    for m in [int(x) for x in sys.argv[1:]] or range(8):
        import mid_cons as MC

        lo, hi = MC.RANGES[m]
        tight(m, str((mpf(lo) + mpf(hi)) / 2), verbose=True)


def mode0_J_suffix(kk="0.27813791"):
    """mode 0: the suffix from the J atom at pi/2 equals e_g - (J - K)(c, s) identically (definitions only), so with
    J = 0: |S|^2 = 1 + 2K cos(g + t) + K^2 = 1 - K(2u - K), u = cos(b + t), g + t = pi - t - b; <= 1 iff
    0 <= K <= 2u, and 2u - K = s p."""
    sub = numeric_point(0, kk)
    D, eqs = defs(0)
    gg = sp.pi - 2 * t - b
    out = {}
    for side in ("L", "R"):
        lst = side_list(0, side, sub)
        i = next(n for n, e in enumerate(lst) if e["kind"] == "atom" and any(tg.startswith("J") for tg in e["tags"])
                 and abs(e["lo"] - float(sp.pi / 2)) < 1e-9)
        Sx = sum((e["vec"][0] for e in lst[i:]), sp.Integer(0))
        Sy = sum((e["vec"][1] for e in lst[i:]), sp.Integer(0))
        JK = D["J"] - D["K"]
        rx = sp.simplify(sp.expand_trig(sp.expand(Sx - C_(gg) + c * JK)))
        ry = sp.simplify(sp.expand_trig(sp.expand(Sy + S_(gg) + s * JK)))
        cg = sp.simplify(sp.expand_trig(C_(gg + t) + C_(b + t)))
        out[side] = (i, rx == 0 and ry == 0 and cg == 0)
    return out


def mode6_full_sum(kk="0.44"):
    """mode 6: the full sum of each side list is (1 - P6, 0), P6 = 1 - cos d - q p the 6->7 switch parameter
    (mid_switch.py); so |S_full| <= 1 iff 0 <= P6 <= 2. Returns (side, x multipliers, y multipliers, control)."""
    sub = numeric_point(6, kk)
    D, eqs = defs(6)
    P6 = 1 - C_(D["d"]) - s * c * D["p"]
    out = {}
    for side in ("L", "R"):
        lst = side_list(6, side, sub)
        Sx = sum((e["vec"][0] for e in lst), sp.Integer(0))
        Sy = sum((e["vec"][1] for e in lst), sp.Integer(0))
        out[side] = (reduce_zero(Sx - (1 - P6), eqs, sub), reduce_zero(Sy, eqs, sub),
                     reduce_zero(Sx - (1 - 1.01 * P6), eqs, sub) is None)
    return out
