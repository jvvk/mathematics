"""Claude: bridge.md switches 20 (mode 19 -> 20) and 21 (20 -> 21), own code.
Quantities (bridge.md 'The two changes of path'):
  20: Po = cos B - cos F (mode 19, increasing), Pn = 2 sin(e - delta) - J (mode 20, increasing);
  21: Po = J (mode 20, decreasing), Pn = p - 2c sin(alp - e) (mode 21, decreasing).
Per window [BR - lo, BR + 1e-9]: signs at the ends, sign of the derivative on the window (implicit derivative on
the Krawczyk enclosure), k* bracketed by bisection on Po. Identification (value equality): at the outgoing zero
the angular unknowns of the incoming mode (20: L, l, A, a, B, b, G, g, p, J; 21: the same without J) are given by
the map of the text (20: lam = B0, alp = G, bet = H, gam = I, p = q p_old, J = 2z; 21: identity); they solve the
incoming angular subsystem (a square subsystem independent of the lengths), whose Krawczyk box at the bracket
contains the mapped outgoing enclosure, so the incoming angular root, hence Pn = 0 and the mass, are common.
Numerical companion: 50-digit residuals of the incoming angular equations and Pn at the mapped outgoing zero.
Covers: outgoing mode on [lo, k*+], incoming on [k*-, hi], relaxing only checks tied to the switch sign:
  20 out (19): pos 'unit' = B - F (B - F >= 0 iff cos B <= cos F, i.e. Po <= 0; B, F in (0, pi));
  20 in (20): hand 'J2sin' = Pn;  21 out (20): order test 'J>0' = Po;  21 in (21): hand 'p2c' = -Pn."""

import json
import os
import sys

import numpy as np
import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat
from mpmath import mp, mpf

import bridge_escape as BE
import bridge_kraw as BK
import bridge_lower as BL
import bridge_upper as BU
import bridge_upper_cert as UC

mp.dps = 50
BR = {20: "0.5112915219", 21: "0.5113345180"}
W9 = mpf("1e-9")
WLO = {20: mpf("0"), 21: mpf("0")}
ANG = {
    20: ("L", "l", "A", "a", "B", "b", "G", "g", "p", "J"),
    21: ("L", "l", "A", "a", "B", "b", "G", "g", "p"),
}
RELAX_O = {20: {"unit"}, 21: {"J>0"}}
RELAX_N = {20: {"J2sin"}, 21: {"p2c"}}


def qexpr(i, which):
    """sympy expression of the switch quantity in the unknowns of its mode."""
    if i == 20 and which == "o":
        ex = BK.system(19)[5]
        return sp.cos(ex["B"]) - sp.cos(ex["F"])
    if i == 20:
        Lv, lv = BU.L, BU.l
        tt = sp.atan(BU.kS)
        # delta = 2t + lam: sin(e - delta) = cos(t + lam) ... e - delta = pi/2 - 3t - lam
        lam = sp.atan(lv / Lv)
        return 2 * sp.sin(sp.pi / 2 - 3 * tt - lam) - BU.J
    if i == 21 and which == "o":
        return BU.J
    tt = sp.atan(BU.kS)
    alp = sp.atan(BU.a / BU.A)
    return BU.p - 2 * BU.c * sp.sin(alp - (sp.pi / 2 - tt))


def _mode(i, which):
    return i - 1 if which == "o" else i


def _enc(i, which, k0, k1):
    """(kb, K, lam-args) of the mode's Krawczyk enclosure."""
    md = _mode(i, which)
    if md == 19:
        kb, kma, K, z0 = BK.krawczyk(k0, k1, 19)
        return kb, K, (BK.k,) + BK.UNK[19], BK._lam
    kb, K = BU.krawczyk(k0, k1, md)
    lam = lambda args, e: sp.lambdify(
        args,
        e,
        modules=[
            BU.sq,
            {
                "atan": lambda v: v.atan(),
                "sin": lambda v: v.sin(),
                "cos": lambda v: v.cos(),
                "pi": arb.pi(),
            },
        ],
    )
    return kb, K, (BU.kS,) + BU.UNK[md], lam


def value(i, which, k0, k1, expr=None):
    kb, K, args, lam = _enc(i, which, k0, k1)
    if K is None:
        return None
    e = qexpr(i, which) if expr is None else expr
    v = lam(args, e)(kb, *K)
    return v if isinstance(v, arb) else arb(v)


def deriv(i, which, k0, k1):
    md = _mode(i, which)
    kb, K, args, lam = _enc(i, which, k0, k1)
    if K is None:
        return None
    if md == 19:
        Z_, eqs = BK.UNK[19], BK.system(19)[1]
        kk = BK.k
        C = BK.compiled(19)
        JZ = arb_mat([[BK.A_(v) for v in row] for row in C["J"](kb, *K)])
        Fk = arb_mat([[-BK.A_(v)] for v in C["Fk"](kb, *K)])
    else:
        Z_ = BU.UNK[md]
        kk = BU.kS
        C = BU.compiled(md)
        JZ = arb_mat([[BU.A_(v) for v in row] for row in C["J"](kb, *K)])
        Fk = arb_mat([[-BU.A_(v)] for v in C["Fk"](kb, *K)])
    dZ = JZ.solve(Fk)
    e = qexpr(i, which)
    tot = lam(args, sp.diff(e, kk))(kb, *K)
    tot = tot if isinstance(tot, arb) else arb(tot)
    for j, zz in enumerate(Z_):
        dj = lam(args, sp.diff(e, zz))(kb, *K)
        tot += (dj if isinstance(dj, arb) else arb(dj)) * dZ[j, 0]
    return tot


def mapped_angles_expr(i):
    """incoming angular unknowns as sympy expressions in the outgoing unknowns."""
    if i == 21:
        return {nm: getattr(BU, nm) for nm in ANG[21]}
    ex = BK.system(19)[5]
    lam, alp, bet, gam = ex["B0"], ex["G"], ex["H"], ex["I"]
    return {
        "L": sp.cos(lam),
        "l": sp.sin(lam),
        "A": sp.cos(alp),
        "a": sp.sin(alp),
        "B": sp.cos(bet),
        "b": sp.sin(bet),
        "G": sp.cos(gam),
        "g": sp.sin(gam),
        "p": ex["q"] * ex["p"],
        "J": ex["J"],
    }


def angular_system(md):
    """the incoming angular equations (indices of BU.system's list) as sympy in the angular unknowns."""
    Z, F, ex = BU.system(md)
    idx = [0, 1, 2, 3, 4, 5, 6, 7, 8] + ([13] if md == 20 else [])
    return [F[j] for j in idx]


def ident_numeric(i, kstar):
    """50 digits: outgoing root at k* (Newton on (Fo, Po)), mapped angular values, incoming angular residuals
    and Pn there; control at k* + 1e-6."""
    md_o = i - 1
    if md_o == 19:
        Zo, eqo, *_ = BK.system(19)
        ko = BK.k
        z0 = BK.point(kstar, 19)
    else:
        Zo, eqo, _ex = BU.system(md_o)
        ko = BU.kS
        z0 = BU.point(kstar, md_o)
    po = qexpr(i, "o")
    X = (ko,) + tuple(Zo)
    Fs = [sp.lambdify(X, e, "mpmath") for e in list(eqo) + [po]]
    sol = mp.findroot(
        lambda *aa: [f(*aa) for f in Fs],
        [mpf(kstar)] + list(z0),
        tol=mpf(10) ** -45,
        maxsteps=60,
    )
    vals = {x: sol[j] for j, x in enumerate(X)}
    mpd = mapped_angles_expr(i)
    angv = {nm: sp.N(sp.sympify(e).subs(vals), 50) for nm, e in mpd.items()}
    subs_in = {getattr(BU, nm): v for nm, v in angv.items()}
    subs_in[BU.kS] = vals[ko]
    res = [
        abs(sp.N(sp.sympify(e).subs(subs_in), 45))
        for e in angular_system(i) + [qexpr(i, "n")]
    ]
    # control
    kc = vals[ko] + mpf("1e-6")
    Fz = [sp.lambdify(tuple(Zo), sp.sympify(e).subs(ko, kc), "mpmath") for e in eqo]
    zc = mp.findroot(
        lambda *aa: [f(*aa) for f in Fz],
        [vals[x] for x in Zo],
        tol=mpf(10) ** -45,
        maxsteps=60,
    )
    vc = {ko: kc, **{x: zc[j] for j, x in enumerate(Zo)}}
    angc = {getattr(BU, nm): sp.N(sp.sympify(e).subs(vc), 40) for nm, e in mpd.items()}
    angc[BU.kS] = kc
    ctl = max(
        abs(sp.N(sp.sympify(e).subs(angc), 30))
        for e in angular_system(i) + [qexpr(i, "n")]
    )
    return {
        "k*": mp.nstr(vals[ko], 30),
        "max residual": float(max(res)),
        "control": float(ctl),
        "ok": bool(max(res) < 1e-25 and ctl > 1e-12),
    }


def ident_interval(i, k1, k2):
    """Krawczyk on the incoming angular subsystem over [k1, k2] (k unknown-free: the lengths do not enter), and
    containment of the mapped outgoing enclosure in its uniqueness box."""
    md = i
    names = ANG[md]
    syms = [getattr(BU, nm) for nm in names]
    eqs = angular_system(md)
    from boxes import ball

    km = (mpf(k1) + mpf(k2)) / 2
    kb = ball(k1, k2)
    kma = arb(mp.nstr(km, 48))
    full = BU.point(km, md)
    zfull = dict(zip([str(z_) for z_ in BU.UNK[md]], full))
    z0 = [zfull[nm] for nm in names]
    f = sp.lambdify([BU.kS] + syms, eqs, modules=[BU.sq])
    fk = sp.lambdify([BU.kS] + syms, [sp.diff(e, BU.kS) for e in eqs], modules=[BU.sq])
    Jl = sp.lambdify(
        [BU.kS] + syms, sp.Matrix(eqs).jacobian(syms).tolist(), modules=[BU.sq]
    )
    N = len(syms)
    z0a = [arb(mp.nstr(v, 48)) for v in z0]
    Jm = Jl(kma, *z0a)
    Mf = np.linalg.inv(
        np.array([[float(BU.A_(Jm[r][c_]).mid()) for c_ in range(N)] for r in range(N)])
    )
    M = arb_mat([[arb(float(Mf[r, c_])) for c_ in range(N)] for r in range(N)])
    dk = kb - kma
    MF0 = M * arb_mat([[BU.A_(v)] for v in f(kma, *z0a)])
    MFk = M * arb_mat([[BU.A_(v)] for v in fk(kb, *z0a)])
    I_ = arb_mat([[arb(int(r == c_)) for c_ in range(N)] for r in range(N)])
    # spreads of the mapped outgoing and the incoming enclosures about z0, then the first contracting radius
    # that exceeds both (uniqueness of the angular root in z0 +- rr)
    kbo, Ko, args, lam = _enc(i, "o", k1, k2)
    mpd = mapped_angles_expr(i)
    worst = 0.0
    for j, nm in enumerate(names):
        v = lam(args, sp.sympify(mpd[nm]))(kbo, *Ko)
        v = v if isinstance(v, arb) else arb(v)
        worst = max(worst, float((v - z0a[j]).abs_upper()))
    kbi, Ki = BU.krawczyk(k1, k2, md)
    if Ki is None:
        return {"ok": False, "why": "incoming krawczyk"}
    vi = dict(zip([str(z_) for z_ in BU.UNK[md]], Ki))
    worst_in = max(float((vi[nm] - z0a[j]).abs_upper()) for j, nm in enumerate(names))
    box = None
    for rr in (1e-14, 1e-13, 1e-12, 3e-12, 1e-11, 1e-10, 1e-9, 1e-8):
        if rr <= max(worst, worst_in):
            continue
        rad = arb(0, rr)
        Zb = [z0a[j] + rad for j in range(N)]
        JZ = arb_mat([[BU.A_(v) for v in row] for row in Jl(kb, *Zb)])
        Cm = I_ - M * JZ
        Kk = [z0a[j] - MF0[j, 0] - MFk[j, 0] * dk + sum((Cm[j, c_] * rad for c_ in range(N)), arb(0))
              for j in range(N)]
        if all((Kk[j] - z0a[j]).abs_upper() < rr for j in range(N)):
            box = (z0a, rr)
            break
    ok = box is not None
    return {
        "ok": ok,
        "radius": box[1] if box else None,
        "max mapped spread": worst,
        "max incoming spread": worst_in,
    }


def box_relaxed(k0, k1, md, relax):
    if md == 19:
        st, gm, gb = BK.enclose(k0, k1, 19, relax)
        if st != "ok":
            return st
        gm["mode"] = gb["mode"] = 19
        if not (gb["ans"] < mpf("2.14")):
            return "ans"
        r = BE.escape(gb, 19)
        if r != "ok":
            return "escape " + r
        r = BL.lower_box(gm, gb)
        return "ok" if r == "ok" else "lower " + r
    return UC.box_ok(k0, k1, md, relax)


def cover(k0, k1, md, relax, w0=mpf("1e-10")):
    n, bad, stack, x = 0, [], [], mpf(k0)
    while x < k1:
        y = min(x + w0, k1)
        stack.append((x, y))
        x = y
    stack.reverse()
    while stack:
        a, b = stack.pop()
        r = box_relaxed(a, b, md, relax)
        if r == "ok":
            n += 1
        elif b - a > mpf("1e-18"):
            m = (a + b) / 2
            stack += [(m, b), (a, m)]
        else:
            bad.append((mp.nstr(a, 22), mp.nstr(b, 22), r))
            if len(bad) > 3:
                break
    return n, bad


def window(i):
    b0 = mpf(BR[i])
    lo, hi = b0 - WLO[i], b0 + W9
    rep = {"lo": mp.nstr(lo, 15), "hi": mp.nstr(hi, 15)}
    sg = 1 if i == 20 else -1  # increasing at 20, decreasing at 21
    po_lo, po_hi = value(i, "o", lo, lo), value(i, "o", hi, hi)
    pn_lo, pn_hi = value(i, "n", lo, lo), value(i, "n", hi, hi)
    rep["Po ends"] = [po_lo.str(5), po_hi.str(5)]
    rep["Pn ends"] = [pn_lo.str(5), pn_hi.str(5)]
    rep["okends"] = bool(sg * po_lo < 0 < sg * po_hi and sg * pn_lo < 0 < sg * pn_hi)
    do, dn = deriv(i, "o", lo, hi), deriv(i, "n", lo, hi)
    rep["Po'"], rep["Pn'"] = (
        (do.str(5) if do is not None else None),
        (dn.str(5) if dn is not None else None),
    )
    rep["okder"] = bool(
        do is not None and dn is not None and sg * do > 0 and sg * dn > 0
    )
    k1, k2 = lo, hi
    for _ in range(80):
        m = (k1 + k2) / 2
        v = value(i, "o", m, m)
        if sg * v < 0:
            k1 = m
        elif sg * v > 0:
            k2 = m
        else:
            break
    rep["k*"] = [mp.nstr(k1, 25), mp.nstr(k2, 25)]
    rep["ident numeric"] = ident_numeric(i, (k1 + k2) / 2)
    rep["ident interval"] = ident_interval(i, k1, k2)
    rep["outgoing"] = cover(lo, k2, i - 1, RELAX_O[i])
    rep["incoming"] = cover(k1, hi, i, RELAX_N[i])
    rep["ok"] = bool(
        rep["okends"]
        and rep["okder"]
        and rep["ident numeric"]["ok"]
        and rep["ident interval"]["ok"]
        and not rep["outgoing"][1]
        and not rep["incoming"][1]
    )
    return rep


if __name__ == "__main__":
    OUT = "bridge_upper_switch.json"
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for i in [int(x) for x in sys.argv[1:]] or [21, 20]:
        res[str(i)] = window(i)
        json.dump(res, open(OUT, "w"), indent=1, default=str)
        print(i, res[str(i)], flush=True)
