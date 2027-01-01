"""Claude: RT4 overlap.md switch windows (own code). Inward order 3 -> 1 -> 0 -> 2; sigma = +1 reads increasing k,
sigma = -1 decreasing k. Brackets of width 1e-7 from the text's table; quantities (overlap.md, last table):
  3 -> 1: Po = tan A (mode 3), Pn = tan A (mode 1);
  1 -> 0: Po = tan D cos C - sin C (mode 1), Pn = s m - tan A (mode 0);
  0 -> 2: Po = s l - tan A (mode 0), Pn = tan A - tan i (mode 2).
Each Po decreases and each Pn increases in the inward direction (checked: signs at the ends, implicit derivative on the
window). Identification at the zero (text): 3 -> 1: A = 0 (B = C = 0, m = o = 0), mode 3's o = mode 1's l;
1 -> 0: C = D, o_0 = o + r0; 0 -> 2: i = A, l2 = tan A, l_2 = l - tan A, tan B, tan C kept. The mapped outgoing
root at k* lies in the incoming Krawczyk uniqueness ball (so it is the incoming root), and 50-digit residuals of the
incoming equations at the mapped point are ~0 (control at k* +- 1e-6).
Meeting windows: mode 2 at the zero of tan i, brackets [.363156988, +1e-9] (+) and [.371504084, +1e-9] (-): tan i
decreasing inward, opposite end signs, mode 2 boxes with the sign of tan i relaxed."""

import json
import os
import sys

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from mpmath import mp, mpf

import ov_kraw as OK
import ov_sweep as SW

mp.dps = 50
BR = {
    (1, 0): "0.3527468",
    (1, 1): "0.3604718",
    (1, 2): "0.3613042",
    (-1, 0): "0.3802561",
    (-1, 1): "0.3754944",
    (-1, 2): "0.3731029",
}
PAIR = {0: (3, 1), 1: (1, 0), 2: (0, 2)}
# relaxes, each tied to the switch sign: 3 -> 1: mode 3 pos A = atan(Po); mode 1: A, B - A (= 2 atan(s sin 2A/(1 - s
# cos 2A)), sign of A), C - B = 2A, m = tan A / s, o = tan A, all of the sign of Pn = tan A. 1 -> 0: mode 1 D - C
# (Po = sin(D - C)/cos D); mode 0 escape mark smA (value - 1 = sin 2A Pn).
RELAX_O, RELAX_N = {}, {}
for _sg in (1, -1):
    RELAX_O[(_sg, 0)] = {"A"}
    RELAX_N[(_sg, 0)] = {"A", "B-A", "C-B", "m", "o"}
    RELAX_O[(_sg, 1)] = {"D-C"}
    RELAX_N[(_sg, 1)] = {"smA"}
    RELAX_O[(_sg, 2)] = {"slA"}  # 0 -> 2: mode 0 escape mark, value - 1 = sin 2A Po
    RELAX_N[(_sg, 2)] = {"A-i"}  # mode 2: A - i, the sign of Pn = tan A - tan i


def qexpr(sg, jj, which):
    mo, mn = PAIR[jj]
    md = (100 if sg == 1 else 200) + (mo if which == "o" else mn)
    Z_, eqs, _s, pos, _z, ex = OK.system(md)
    if jj == 0:
        return OK.z
    if jj == 1:
        return (
            OK.tD * sp.cos(ex["C"]) - sp.sin(ex["C"])
            if which == "o"
            else ex["s"] * OK.m - OK.z
        )
    return ex["s"] * OK.l - OK.z if which == "o" else OK.z - OK.ti


def mapping(sg, jj):
    """incoming unknowns as expressions in the outgoing unknowns (at the outgoing zero)."""
    z, cg, p, J, n, m, l, o, tD, r0, ti, tB, tC, l2 = (
        OK.z,
        OK.cg,
        OK.p,
        OK.J,
        OK.n,
        OK.m,
        OK.l,
        OK.o,
        OK.tD,
        OK.r0,
        OK.ti,
        OK.tB,
        OK.tC,
        OK.l2,
    )
    if (
        jj == 0
    ):  # mode 3 (z, cg, p, J, n, o, tD, r0) -> mode 1 (z, cg, p, J, n, m, l, o, tD, r0)
        return {
            z: sp.Integer(0),
            cg: cg,
            p: p,
            J: J,
            n: n,
            m: sp.Integer(0),
            l: o,
            o: sp.Integer(0),
            tD: tD,
            r0: r0,
        }
    if jj == 1:  # mode 1 -> mode 0 (z, cg, p, J, n, m, l, o)
        return {z: z, cg: cg, p: p, J: J, n: n, m: m, l: l, o: o + r0}
    md0 = 100 if sg == 1 else 200
    ex = OK.system(md0 + 0)[5]
    return {
        z: z,
        cg: cg,
        p: p,
        J: J,
        n: n,
        m: m,
        l: l - z,
        o: o,
        ti: z,
        tB: sp.tan(ex["B"]),
        tC: sp.tan(ex["C"]),
        l2: z,
    }


def modes(sg, jj):
    mo, mn = PAIR[jj]
    b = 100 if sg == 1 else 200
    return b + mo, b + mn


def value(md, expr, k0, k1):
    kb, kma, K, z0 = OK.krawczyk(mpf(k0), mpf(k1), md)
    if K is None:
        return None
    f = OK._lam((OK.k,) + OK.UNK[md], expr)
    v = f(kb, *K)
    return v if isinstance(v, OK.arb) else OK.arb(v)


def deriv(md, expr, k0, k1):
    C = OK.compiled(md)
    kb, kma, K, z0 = OK.krawczyk(mpf(k0), mpf(k1), md)
    if K is None:
        return None
    JZ = OK.arb_mat([[OK.A_(v) for v in row] for row in C["J"](kb, *K)])
    Fk = OK.arb_mat([[-OK.A_(v)] for v in C["Fk"](kb, *K)])
    dZ = JZ.solve(Fk)
    args = (OK.k,) + OK.UNK[md]
    tot = OK.A_(OK._lam(args, sp.diff(expr, OK.k))(kb, *K))
    for j_, zz in enumerate(OK.UNK[md]):
        tot += OK.A_(OK._lam(args, sp.diff(expr, zz))(kb, *K)) * dZ[j_, 0]
    return tot


def ident_numeric(sg, jj, kstar):
    mo, mn = modes(sg, jj)
    Zo, eqo = OK.system(mo)[:2]
    po = qexpr(sg, jj, "o")
    X = (OK.k,) + tuple(Zo)
    Fs = [sp.lambdify(X, e, "mpmath") for e in list(eqo) + [po]]
    z0 = OK.point(kstar, mo)
    sol = mp.findroot(
        lambda *a: [f(*a) for f in Fs],
        [mpf(kstar)] + list(z0),
        tol=mpf(10) ** -45,
        maxsteps=80,
    )
    vals = dict(zip(X, sol))
    mpd = mapping(sg, jj)
    Zn, eqn = OK.system(mn)[:2]
    newv = {zz: sp.N(sp.sympify(mpd[zz]).subs(vals), 50) for zz in Zn}
    newv[OK.k] = vals[OK.k]
    res = max(
        abs(sp.N(sp.sympify(e).subs(newv), 40))
        for e in list(eqn) + [qexpr(sg, jj, "n")]
    )
    kc = vals[OK.k] + mpf("1e-6")
    zc = OK.point(kc, mo)
    vc = dict(zip(Zo, zc))
    vc[OK.k] = kc
    nc = {zz: sp.N(sp.sympify(mpd[zz]).subs(vc), 40) for zz in Zn}
    nc[OK.k] = kc
    ctl = max(abs(sp.N(sp.sympify(e).subs(nc), 30)) for e in list(eqn))
    return {
        "k*": mp.nstr(vals[OK.k], 30),
        "residual": float(res),
        "control": float(ctl),
        "ok": bool(res < 1e-30 and ctl > 1e-12),
    }, vals


def contained(sg, jj, k1, k2):
    """X = hull(mapped outgoing enclosure, incoming enclosure) widened; Krawczyk K(X) = c - M F(kb, c) +
    (I - M J(kb, X))(X - c) strictly inside X proves a unique incoming root in X for every k in [k1, k2]; the incoming
    enclosure is that root, and the mapped outgoing point, an incoming root by the identification, is too."""
    mo, mn = modes(sg, jj)
    kbo, _, Ko, _ = OK.krawczyk(mpf(k1), mpf(k2), mo)
    kbn, kman, Kn, z0n = OK.krawczyk(mpf(k1), mpf(k2), mn)
    if Ko is None or Kn is None:
        return False, "krawczyk"
    mpd = mapping(sg, jj)
    argo = (OK.k,) + OK.UNK[mo]
    V = [OK.A_(OK._lam(argo, sp.sympify(mpd[zz]))(kbo, *Ko)) for zz in OK.UNK[mn]]
    H = [V[j_].union(Kn[j_]) for j_ in range(len(V))]
    worst = max(float((V[j_] - Kn[j_]).abs_upper()) for j_ in range(len(V)))
    C = OK.compiled(mn)
    N = len(H)
    import numpy as np

    cen = [OK.arb(H[j_].mid()) for j_ in range(N)]
    Jm = C["J"](kman, *cen)
    Mf = np.linalg.inv(np.array([[float(OK.A_(Jm[r][c_]).mid()) for c_ in range(N)] for r in range(N)]))
    Mm = OK.arb_mat([[OK.arb(float(Mf[r, c_])) for c_ in range(N)] for r in range(N)])
    for fac in (2, 4, 16, 64, 256, 1024, 4096, 16384, 65536, 262144):
        rr = max(float(H[j_].rad()) for j_ in range(N)) * fac + 1e-30
        X = [cen[j_] + OK.arb(0, rr) for j_ in range(N)]
        F0 = Mm * OK.arb_mat([[OK.A_(v)] for v in C["F"](kbn, *cen)])
        JX = OK.arb_mat([[OK.A_(v) for v in row] for row in C["J"](kbn, *X)])
        I_ = OK.arb_mat([[OK.arb(int(r == c_)) for c_ in range(N)] for r in range(N)])
        Cm = I_ - Mm * JX
        Kk = [cen[r] - F0[r, 0] + sum((Cm[r, c_] * (X[c_] - cen[c_]) for c_ in range(N)), OK.arb(0)) for r in range(N)]
        if all(bool((Kk[r] - cen[r]).abs_upper() < X[r].rad()) for r in range(N)):
            return True, worst
    return False, worst


def window(sg, jj):
    b0 = mpf(BR[(sg, jj)])
    lo, hi = b0, b0 + mpf("1e-7")
    mo, mn = modes(sg, jj)
    po, pn = qexpr(sg, jj, "o"), qexpr(sg, jj, "n")
    # inward = increasing k for sg = +1 (outgoing at lo), decreasing for sg = -1 (outgoing at hi)
    a_in, a_out = (hi, lo) if sg == 1 else (lo, hi)
    rep = {"window": [mp.nstr(lo, 12), mp.nstr(hi, 12)], "modes": [mo, mn]}
    Vo = [value(mo, po, x, x) for x in (a_out, a_in)]
    Vn = [value(mn, pn, x, x) for x in (a_out, a_in)]
    rep["Po out/in"] = [v.str(5) for v in Vo]
    rep["Pn out/in"] = [v.str(5) for v in Vn]
    rep["okends"] = bool(Vo[0] > 0 > Vo[1] and Vn[0] < 0 < Vn[1])
    do, dn = deriv(mo, po, lo, hi), deriv(mn, pn, lo, hi)
    rep["Po'"], rep["Pn'"] = (do.str(5) if do else None), (dn.str(5) if dn else None)
    # d/dk inward: sg * d/dk; Po decreasing inward, Pn increasing
    rep["okder"] = bool(
        do is not None and dn is not None and sg * do < 0 and sg * dn > 0
    )
    k1, k2 = lo, hi
    for _ in range(80):
        m_ = (k1 + k2) / 2
        v = value(mo, po, m_, m_)
        # Po > 0 on the outgoing side
        if (v > 0) == (sg == 1):
            k1 = m_
        else:
            k2 = m_
    rep["k*"] = [mp.nstr(k1, 25), mp.nstr(k2, 25)]
    idn, _ = ident_numeric(sg, jj, (k1 + k2) / 2)
    rep["ident numeric"] = idn
    okc, worst = contained(sg, jj, k1, k2)
    rep["contained"], rep["mapped spread"] = okc, worst
    out_rng = (lo, k2) if sg == 1 else (k1, hi)
    in_rng = (k1, hi) if sg == 1 else (lo, k2)
    rep["outgoing"] = SW.cover(
        out_rng[0], out_rng[1], mo, RELAX_O.get((sg, jj), ()), w0=mpf("1e-8")
    )
    rep["incoming"] = SW.cover(
        in_rng[0], in_rng[1], mn, RELAX_N.get((sg, jj), ()), w0=mpf("1e-8")
    )
    rep["ok"] = bool(
        rep["okends"]
        and rep["okder"]
        and idn["ok"]
        and okc
        and not rep["outgoing"][1]
        and not rep["incoming"][1]
    )
    return rep


MEET = {1: "0.363156988", -1: "0.371504084"}


def meeting(sg):
    md = 102 if sg == 1 else 202
    lo, hi = mpf(MEET[sg]), mpf(MEET[sg]) + mpf("1e-9")
    a_out, a_in = (lo, hi) if sg == 1 else (hi, lo)
    v = [value(md, OK.ti, x, x) for x in (a_out, a_in)]
    d = deriv(md, OK.ti, lo, hi)
    rep = {
        "window": [mp.nstr(lo, 12), mp.nstr(hi, 12)],
        "tan i out/in": [x.str(5) for x in v],
        "d tan i / dk": d.str(5) if d else None,
    }
    rep["okends"] = bool(v[0] > 0 > v[1])
    rep["okder"] = bool(d is not None and sg * d < 0)
    rep["cover"] = SW.cover(lo, hi, md, ("i", "A-i", "sband"), w0=mpf("1e-10"))
    rep["ok"] = bool(rep["okends"] and rep["okder"] and not rep["cover"][1])
    return rep


if __name__ == "__main__":
    OUT = "ov_switch.json"
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    args = sys.argv[1:] or ["+0", "+1", "+2", "-0", "-1", "-2", "m+", "m-"]
    for a in args:
        if a.startswith("m"):
            rep = meeting(1 if a[1] == "+" else -1)
        else:
            rep = window(1 if a[0] == "+" else -1, int(a[1]))
        res[a] = rep
        json.dump(res, open(OUT, "w"), indent=1, default=str)
        print(a, rep, flush=True)
