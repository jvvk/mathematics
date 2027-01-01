"""Claude: RT4 middle.md lower bound, tight family (both t late): every suffix with down whose norm is 1 at the root
equals a unit tangent e_X there, as an exact identity (sympy): by the definitions, or as a combination of the mode's
equations with constant multipliers. Mode 6 first eliminates its angle equations exactly (A = B: z = sin(e - A);
R = C: v0 = sin(e - C)). Measure from the text (mid4_lower), symbols from mid4_kraw. Same conventions as
direct_lower_sym (outward local coordinates, left x negated, down split Z left / rest right)."""

import inspect
import json
import os
import sys
import types

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)

import direct_lower_sym as DLS
import mid4_kraw as MK

k, t, s, c, q = MK.k, MK.t, MK.s, MK.c, MK.q
NRM, rot, band_int = DLS.NRM, DLS.rot, DLS.band_int


def tests(mode, ex):
    T = [
        ("atom", "p0", sp.Integer(0), None, ex["p"]),
        ("atom", "j", sp.pi + t, None, ex["j"]),
        ("atom", "J", sp.pi / 2 + t, None, ex["J"]),
    ]
    if mode <= 10:
        T.append(("band", "SD", sp.pi + ex["S"], sp.pi + ex["D"], sp.Integer(1)))
    if mode >= 8:
        T.append(("band", "XX", sp.pi + ex["X"], sp.pi + ex["X1"], sp.Integer(1)))
    if mode >= 7:
        T.append(("band", "Pa", sp.pi + ex["P"], sp.pi + ex["a0"], 1 / s))
    if mode <= 8:
        T.append(("band", "Mab", sp.pi + ex["a"], sp.pi + ex["b"], 1 / s))
    return T


# direct_lower_sym's routines bound to this module (DK -> a shim exposing mid4_kraw's system, point, UNK)
DK = types.SimpleNamespace(
    system=MK.system, point=MK.point, UNK=MK.UNK, k=k, z=MK.z, v0=MK.v0s
)
for _nm in ("elements", "lists_at", "suffix"):
    exec(inspect.getsource(getattr(DLS, _nm)), globals())
ANGLE_NAMES = ["S", "D", "X", "X1", "P", "a0", "a", "b", "C", "G", "A", "H", "F", "I"]


def tight_family(mode, kv, tol=1e-12):
    import math

    import numpy as np
    from mpmath import mpf

    root = MK.point(mpf(kv), mode)
    Zs = MK.UNK[mode]
    sub = dict(zip(Zs, [sp.Float(str(v), 45) for v in root]))
    sub[k] = sp.Float(kv, 45)
    perts = []
    for r_ in range(len(Zs) + 2):
        pt = {
            zz: v + sp.Float(str(0.0113 + 0.0071 * r_)) * ((i * 7 + r_ * 3) % 5 - 2)
            for i, (zz, v) in enumerate(sub.items())
            if zz != k
        }
        pt[k] = sub[k] + sp.Float("0.001") * r_
        perts.append(pt)
    Z, eqs, ex, side_l, down = lists_at(mode, sub)
    elim, drop = {}, []
    if mode == 6:
        e_ = sp.pi / 2 - t
        elim = {MK.z: sp.sin(e_ - ex["A"]), MK.v0s: sp.sin(e_ - ex["C"])}
        drop = [
            i
            for i, eq in enumerate(eqs)
            if eq == ex["A"] - (e_ - sp.asin(MK.z))
            or eq == (e_ - sp.asin(MK.v0s)) - ex["C"]
        ]
        assert len(drop) == 2, drop
    eqs = [sp.sympify(eq).subs(elim) for i, eq in enumerate(eqs) if i not in drop]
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
            if abs(sx * sx + sy * sy - 1) > 1e-12:
                continue
            names, target = [], {}
            for nm in [n_ for n_ in ANGLE_NAMES if n_ in ex] + ["e"]:
                ang = sp.pi / 2 - t if nm == "e" else ex[nm]
                target[nm] = (sp.cos(ang), -sp.sin(ang))
            if "top0" in ex:  # e_{B0} = (top0, -top1), e_{-B0} = (top0, top1): |top| = 1 is an equation
                target["B0"] = (ex["top0"], -ex["top1"])
                target["-B0"] = (ex["top0"], ex["top1"])
            for nm, (tx, ty) in target.items():
                if abs(N(tx, sub) - sx) < tol and abs(N(ty, sub) - sy) < tol:
                    names.append(nm)
            if not names:
                out.append(
                    (
                        sd,
                        i,
                        e["tag"],
                        ["UNNAMED", math.degrees(math.atan2(-sy, sx))],
                        None,
                        None,
                        None,
                        None,
                    )
                )
                continue
            tx, ty = target[names[0]]
            res = [Sx - tx, Sy - ty]
            by_defs = all(abs(N(r, pt)) < 1e-22 for r in res for pt in perts[:2])
            lam = None
            if not by_defs:
                A_ = np.array([[N(eq, pt) for eq in eqs] for pt in perts])
                lam = []
                for r in res:
                    bvec = np.array([N(r, pt) for pt in perts])
                    sol, *_ = np.linalg.lstsq(A_, bvec, rcond=None)
                    lam.append(
                        (
                            list(np.round(sol, 12)),
                            float(np.max(np.abs(A_ @ sol - bvec))),
                        )
                    )
            out.append(
                (
                    sd,
                    i,
                    e["tag"],
                    names,
                    by_defs,
                    lam,
                    [sp.sympify(r).subs(elim) for r in res],
                    eqs,
                )
            )
    return out


def top9_identity(kv="0.425"):
    """mode 9: the full left suffix (and the right one, mirrored) (p0 .. down) minus top = (cos H + q p, c^2 p - sin H) is minus the two components
    of the 'three' equation, identically (the list order is fixed from the root at kv)."""
    import direct_escape_sym as ES
    from mpmath import mpf

    mode = 9
    root = MK.point(mpf(kv), mode)
    sub = dict(zip(MK.UNK[mode], [sp.Float(str(v), 45) for v in root]))
    sub[k] = sp.Float(kv, 45)
    Z, eqs, ex, side_l, down = lists_at(mode, sub)
    Sx, Sy = suffix("L", side_l["L"], 0, down, ex)
    H, p = ex["H"], ex["p"]
    three = eqs[5], eqs[6]  # mode 9 equations: [measure, (Y-K).n_C, (V-U2).n_F - 1/s, c x + V.n_e - 1, s l2 - u, three]
    rx = Sx - (sp.cos(H) + MK.q * p) + three[0]
    ry = Sy - (MK.c**2 * p - sp.sin(H)) + three[1]
    # right: the full suffix (j .. down) is (top0, -top1): minus three[0], plus three[1]
    Rx, Ry = suffix("R", side_l["R"], 0, down, ex)
    qx = Rx - (sp.cos(H) + MK.q * p) + three[0]
    qy = Ry + (MK.c**2 * p - sp.sin(H)) - three[1]
    return {"L": bool(ES.is_zero(rx)) and bool(ES.is_zero(ry)), "R": bool(ES.is_zero(qx)) and bool(ES.is_zero(qy))}


def prove_tight(mode, kv):
    import direct_escape_sym as ES

    res = []
    for row in tight_family(mode, kv):
        sd, i, tag, names, by_defs, lam, resx, eqs = row
        if names and names[0] == "UNNAMED":
            res.append((sd, i, tag, "UNNAMED", None, [False]))
            continue
        ok = []
        for comp, r in enumerate(resx):
            if by_defs:
                lamc = [0] * len(eqs)
            else:
                if (
                    max(abs(x - round(x)) for x in lam[comp][0]) > 1e-8
                    or lam[comp][1] > 1e-12
                ):
                    ok.append(("nofit", lam[comp]))
                    continue
                lamc = [int(round(x)) for x in lam[comp][0]]
            ok.append(
                bool(
                    ES.is_zero(
                        r - sum((lc * eq for lc, eq in zip(lamc, eqs)), sp.Integer(0))
                    )
                )
            )
        res.append((sd, i, tag, names[0], by_defs, ok))
    return res


if __name__ == "__main__":
    from mpmath import mp, mpf

    import mid4_cons as MC

    probe_only = sys.argv[1:2] == ["probe"]
    modes = [int(x) for x in sys.argv[2 if probe_only else 1 :]] or range(6, 12)
    OUT = "mid4_lower_sym.json"
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for md in modes:
        lo, hi = map(mpf, MC.RANGES[md])
        kv = mp.nstr((lo + hi) / 2, 20)
        if probe_only:
            for row in tight_family(md, kv):
                print(md, row[:5], [x[1] for x in row[5]] if row[5] else "", flush=True)
            continue
        if str(md) in res:
            continue
        res[str(md)] = prove_tight(md, kv)
        json.dump(res, open(OUT, "w"), indent=1, default=str)
        print(md, res[str(md)], flush=True)
