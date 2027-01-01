"""Claude: direct.md lower bound, tight family (both t late): every suffix with down that starts at an element of the
main rows equals the unit tangent there. Own scaled normals and rotation; masses and angles are direct_kraw's sympy
expressions in the unknowns. Local coordinates outward (left x negated), angle phi = atan2(outward x, y) from up.
Down: left share Z, right share the rest (direct.md 'Split exact down as Z, p + sJ + cj - Z')."""

import sys

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)

import direct_kraw as DK

k, t, s, c, q = DK.k, DK.t, DK.s, DK.c, DK.q
NRM = {"P": (q, s**2), "Q": (-q, c**2), "N": (sp.Integer(0), -sp.Integer(1))}


def rot(v, u):
    return (v[0] * sp.cos(u) + v[1] * sp.sin(u), -v[0] * sp.sin(u) + v[1] * sp.cos(u))


def band_int(v, u0, u1, rho):
    F = lambda u: (
        v[0] * sp.sin(u) - v[1] * sp.cos(u),
        v[0] * sp.cos(u) + v[1] * sp.sin(u),
    )
    return tuple(rho * (F(u1)[i] - F(u0)[i]) for i in (0, 1))


def tests(mode, ex):
    T = [
        ("atom", "p0", sp.Integer(0), None, ex["p"]),
        ("atom", "j", sp.pi + t, None, ex["j"]),
    ]
    if mode >= 2:
        T.append(("atom", "J", sp.pi / 2 + t, None, ex["J"]))
    T.append(("band", "Mab", sp.pi + ex["a"], sp.pi + ex["b"], 1 / s))
    if mode <= 3:
        T.append(("band", "MCR", sp.pi + ex["C"], sp.pi + ex["R"], sp.Integer(1)))
    if mode <= 0:
        T.append(("band", "Q", t + ex["R"], t + ex["G"], 1 / c))
    if mode != 5:
        T.append(("band", "L", sp.pi - ex["B"], sp.pi - ex["A"], sp.Integer(1)))
    return T


def elements(mode):
    Z, eqs, signs, pos, zero_ok, ex = DK.system(mode)
    out = []
    for kind, tag, u0, u1, m in tests(mode, ex):
        for nn, v in NRM.items():
            vec = (
                tuple(m * x for x in rot(v, u0))
                if kind == "atom"
                else band_int(v, u0, u1, m)
            )
            out.append(dict(kind=kind, tag=tag + nn, vec=vec, u0=u0, u1=u1, v=v, m=m))
    return Z, eqs, ex, out


def lists_at(mode, sub):
    """numeric classification at a point: per side the ordered elements (start angle, end angle, element)."""
    Z, eqs, ex, els = elements(mode)
    N = lambda e: complex(sp.N(e.subs(sub), 40)).real
    side_l = {"L": [], "R": []}
    down = []
    for e in els:
        us = [e["u0"]] if e["kind"] == "atom" else [e["u0"], e["u1"]]
        angs = []
        sd = None
        for uu in us:
            x, y = [N(w) for w in rot(e["v"], uu)]
            if abs(x) < 1e-25:
                sd = "down"
                break
            s_ = "R" if x > 0 else "L"
            assert sd in (None, s_), ("band crosses", e["tag"])
            sd = s_
            ox = -x if s_ == "L" else x
            import math

            angs.append(math.atan2(ox, y))
        if sd == "down":
            down.append(e)
            continue
        side_l[sd].append((min(angs), max(angs), e))
    for sd in side_l:
        side_l[sd].sort(key=lambda z: (z[0], z[1]))
    return Z, eqs, ex, side_l, down


def suffix(side, lst, i, down, ex):
    """symbolic suffix from list index i through down (outward local coordinates)."""
    Sx = sum(
        (-(e["vec"][0]) if side == "L" else e["vec"][0] for _, _, e in lst[i:]),
        sp.Integer(0),
    )
    Sy = sum((e["vec"][1] for _, _, e in lst[i:]), sp.Integer(0))
    down_tot = sum((-e["vec"][1] for e in down), sp.Integer(0))
    share = ex["Z"] if side == "L" else down_tot - ex["Z"]
    return Sx, Sy - share


def probe(mode, kv):
    from mpmath import mpf

    root = DK.point(mpf(kv), mode)
    Zs = DK.UNK[mode]
    sub = dict(zip(Zs, [sp.Float(str(v), 45) for v in root]))
    sub[k] = sp.Float(kv, 45)
    pert = {
        zz: v + sp.Float("0.0137") * (i + 1)
        for i, (zz, v) in enumerate(sub.items())
        if zz != k
    }
    pert[k] = sub[k]
    Z, eqs, ex, side_l, down = lists_at(mode, sub)
    out = []
    for sd, lst in side_l.items():
        for i, (a0, a1, e) in enumerate(lst):
            Sx, Sy = suffix(sd, lst, i, down, ex)
            n2 = sp.expand(Sx**2 + Sy**2 - 1)
            r0 = [complex(sp.N(n2.subs(sub), 30)).real]
            nr = 1 + r0[0]
            rp = [complex(sp.N(n2.subs(pert), 30)).real]
            out.append((sd, i, e["tag"], round(a0, 6), round(a1, 6), nr, r0, rp))
    return out


if __name__ == "__main__":
    from mpmath import mp, mpf

    from direct_cons import RANGES

    for md in [int(x) for x in sys.argv[1:]] or range(-1, 6):
        lo, hi = map(mpf, RANGES[md])
        kv = mp.nstr((lo + hi) / 2, 20)
        print("mode", md, kv)
        for row in probe(md, kv):
            sd, i, tag, a0, a1, nr, r0, rp = row
            flag = (
                ("UNIT-defs" if max(map(abs, rp)) < 1e-25 else "UNIT-eqs")
                if max(map(abs, r0)) < 1e-25
                else ""
            )
            print(f"   {sd} {i:2d} {tag:6s} [{a0:.5f},{a1:.5f}] |S|={nr:.12f} {flag}")


ANGLE_NAMES = ["D", "a", "b", "C", "R", "G", "F", "B", "A", "H"]


def tight_family(mode, kv, tol=1e-12):
    """for every suffix at the root with |S| = 1: the named angle X with S = e_X (outward local), the vector
    residual S - e_X as sympy expressions, and whether it vanishes at a perturbed point (by definitions)."""
    from mpmath import mpf
    import math

    root = DK.point(mpf(kv), mode)
    Zs = DK.UNK[mode]
    sub = dict(zip(Zs, [sp.Float(str(v), 45) for v in root]))
    sub[k] = sp.Float(kv, 45)
    perts = []
    for r_ in range(len(Zs) + 2):
        pt = {zz: v + sp.Float(str(0.0113 + 0.0071 * r_)) * ((i * 7 + r_ * 3) % 5 - 2) for i, (zz, v) in
              enumerate(sub.items()) if zz != k}
        pt[k] = sub[k] + sp.Float("0.001") * r_
        perts.append(pt)
    Z, eqs, ex, side_l, down = lists_at(mode, sub)
    # exact elimination of the angle equations R = C (modes 4, 5) and A = B (mode 5)
    elim = {}
    if mode == 5:
        elim[DK.z] = sp.sin(sp.pi / 2 - t - ex["A"])
    if mode >= 4:
        elim[DK.v0] = sp.sin(sp.pi / 2 - t - ex["C"])
    drop = []
    if mode >= 4:
        drop = [i for i, eq in enumerate(eqs) if eq == ex["R"] - ex["C"] or (mode == 5 and eq == ex["A"] - ex["B"])]
        assert len(drop) == (2 if mode == 5 else 1), drop
    eqs = [sp.sympify(eq).subs(elim) for i, eq in enumerate(eqs) if i not in drop]
    kept = [zz for zz in Zs if zz not in elim]
    for pt in perts:
        for zz in elim:
            pt.pop(zz, None)
    _cache = {}

    def N(e, sb):
        key = id(e)
        if key not in _cache:
            ee = sp.sympify(e).subs(elim)
            syms = sorted(ee.free_symbols, key=str)
            _cache[key] = (syms, sp.lambdify(syms, ee, modules="mpmath"), e)
        syms, f, _ = _cache[key]
        from mpmath import mpf as _m
        return float(f(*[_m(str(sb[x])) for x in syms]))
    out = []
    for sd, lst in side_l.items():
        for i, (a0, a1, e) in enumerate(lst):
            Sx, Sy = suffix(sd, lst, i, down, ex)
            sx, sy = N(Sx, sub), N(Sy, sub)
            if abs(sx * sx + sy * sy - 1) > 1e-12:  # float filter only; identities are then proved exactly
                continue
            names = []
            for nm in ANGLE_NAMES + ["e"]:
                ang = ex.get(nm, sp.pi / 2 - t) if nm != "e" else sp.pi / 2 - t
                if abs(N(sp.cos(ang), sub) - sx) < tol and abs(-N(sp.sin(ang), sub) - sy) < tol:
                    names.append(nm)
            assert names, ("unnamed tangent", sd, i, e["tag"], math.degrees(math.atan2(-sy, sx)))
            X = ex[names[0]] if names[0] != "e" else sp.pi / 2 - t
            res = [Sx - sp.cos(X), Sy + sp.sin(X)]
            by_defs = all(abs(N(r, pt)) < 1e-22 for r in res for pt in perts[:2])
            lam = None
            if not by_defs:
                # constant multipliers: residual = sum lam_i eq_i at all perturbed points (least squares)
                import numpy as np

                A_ = np.array([[N(eq, pt) for eq in eqs] for pt in perts])
                lam = []
                for r in res:
                    bvec = np.array([N(r, pt) for pt in perts])
                    sol, *_ = np.linalg.lstsq(A_, bvec, rcond=None)
                    err = np.max(np.abs(A_ @ sol - bvec))
                    lam.append((list(np.round(sol, 12)), float(err)))
            out.append((sd, i, e["tag"], names, by_defs, lam, drop, [sp.sympify(r).subs(elim) for r in res], eqs))
    return out


def is_zero(e):
    import direct_escape_sym as ES

    return ES.is_zero(e)


def prove_tight(mode, kv):
    """each tight suffix: residual component - sum lam_i eq_i == 0 exactly (lam rounded to integers, sympy)."""
    res = []
    for row in tight_family(mode, kv):
        sd, i, tag, names, by_defs, lam, drop, resx, eqs = row
        ok = []
        for comp, r in enumerate(resx):
            if by_defs:
                lamc = [0] * len(eqs)
            else:
                lamc = [int(round(x)) for x in lam[comp][0]]
                assert max(abs(x - round(x)) for x in lam[comp][0]) < 1e-8, lam[comp]
            ok.append(is_zero(r - sum((lc * eq for lc, eq in zip(lamc, eqs)), sp.Integer(0))))
        res.append((sd, i, tag, names[0], by_defs, ok))
    return res
