"""Claude: the seven mode changes of RT4 insert.md (12..18), own code, as mid4_switch did for middle.md.
Switch i: outgoing mode i - 1 (mode 11 is middle.md's, mid4_kraw), incoming mode i (ins_kraw), window
W = [b, b + 1e-9] at the table's bracket start b. Signs from the text's table, both increasing through zero (outgoing
valid while Po <= 0, incoming valid once Pn >= 0):
 12: Po = |U2 - Em|^2 - (1/s - 1)^2                         Pn = sin((r2 - r1)/2) = sH
 13: Po = (1 - s cos(P - D)) sin(L - P) - s sin(P - D)(1 + cos(L - P))   Pn = (K1 - K0).e_Z1
 14: Po = (1 - s) u0 - s b2                                   Pn = cos Z1 - cos Z2
 15: Po = cos P - cos D                                       Pn = cos P - cos D
 16: Po = cos C - cos X                                       Pn = v2 - u
 17: Po = -u                                                  Pn = u
 18: Po = cos C - cos D                                       Pn = (Tr - K0).n_D
Per window: 1. Po(b) < 0 < Po(b + 1e-9), Pn(b) < 0 < Pn(b + 1e-9); 2. Po' > 0, Pn' > 0 on W (implicit derivative on
the Krawczyk enclosure over W): unique zeros; 3. k_o* bracketed by bisection; 4. the mapped outgoing enclosure on the
bracket lies in the incoming Krawczyk uniqueness ball; with the exact identification (ins_ident) the mapped point is
the incoming root at k_o*, so the zeros coincide; 5. outgoing branch certified on [b, k*+], incoming on [k*-, b + 1e-9],
relaxing only the switch quantity and its exact equivalents (RELAX). Results in ins_switch.json."""

import json
import os
import sys

import numpy as np
import sympy as sp
from flint import arb, arb_mat
from mpmath import mp, mpf

import ins_escape as IE
import ins_kraw as IK
import ins_lower as IL
import mid4_escape as ME
import mid4_kraw as MK
import mid4_lower as ML

mp.dps = 50
BR = {
    12: "0.456416557",
    13: "0.468592032",
    14: "0.468981974",
    15: "0.473964466",
    16: "0.485237014",
    17: "0.487251767",
    18: "0.507226518",
}
W9 = mpf("1e-9")
# window 13 starts 2e-9 lower: the mode 12 sweep's gap test (crit13) fails on [.4685920306, .468592032],
# where only the switch-sign tie (Po13 < 0, so the crit13 relax) closes it
# window 12 starts 4e-9 lower: the mode 11 sweep's (E, E, U2) dominance row needs Po12 <= 0, which the box
# enclosures no longer certify on [.456416554, .456416557]; there only the switch sign (Po12_ok relax) gives it
WLO = {13: mpf("2e-9"), 12: mpf("4e-9")}


def mod(mode):
    return MK if mode == 11 else IK


def qexpr(i, which):
    mode = i - 1 if which == "o" else i
    ex = mod(mode).system(mode)[5]
    s = IK.s
    cos, sin = sp.cos, sp.sin
    if which == "o":
        if i == 12:
            return (ex["U2x"] + ex["x"]) ** 2 + ex["U2y"] ** 2 - (1 / s - 1) ** 2
        if i == 13:
            P, D, L = ex["P"], ex["D"], ex["L"]
            return (1 - s * cos(P - D)) * sin(L - P) - s * sin(P - D) * (1 + cos(L - P))
        if i == 14:
            return (1 - s) * ex["u0"] - s * ex["b2"]
        if i == 15:
            return cos(ex["P"]) - cos(ex["D"])
        if i == 16:
            return cos(ex["C"]) - cos(ex["X"])
        if i == 17:
            return -ex["u"]
        if i == 18:
            return cos(ex["C"]) - cos(ex["D"])
    else:
        if i == 12:
            return IK.sH
        if i == 13:
            Z1 = ex["Z1"]
            return (ex["K1x"] - ex["K0x"]) * cos(Z1) - (ex["K1y"] - ex["K0y"]) * sin(Z1)
        if i == 14:
            return cos(ex["Z1"]) - cos(ex["Z2"])
        if i == 15:
            return cos(ex["P"]) - cos(ex["D"])
        if i == 16:
            return ex["v2"] - ex["u"]
        if i == 17:
            return ex["u"]
        if i == 18:
            D = ex["D"]
            return (ex["Trx"] - ex["K0x"]) * sin(D) + (ex["Try"] - ex["K0y"]) * cos(D)


def mapping(i):
    """incoming unknowns as expressions in the outgoing unknowns (insert.md 'Switches')."""
    o = i - 1
    exo = mod(o).system(o)[5]
    base = (IK.z, IK.m, IK.d0, IK.xy, IK.u, IK.z2, IK.J, IK.rho, IK.v2)
    if i == 12:
        d = {b_: getattr(MK, {"J": "J_"}.get(str(b_), str(b_))) for b_ in base}
        d[IK.cD] = sp.cos(exo["D"])
        d[IK.cP] = sp.cos(exo["P"])
        d[IK.cM] = -exo["U2y"] / (
            1 / MK.s - 1
        )  # n_Mid = -(U2 - Em)/(1/s - 1), Em = (-x, 0)
        d[IK.sH] = sp.Integer(0)
        return d
    d = {x: x for x in IK.UNK[o]}
    if i == 16:
        d[IK.v2] = IK.u  # the U3 parameter: u in 15, v2 in 16
    if i == 17:
        d[IK.u] = -IK.u  # tan((R - C)/2) = -tan((C - a0)/2) at R = a0
        d[IK.Gs] = exo["G"]
    return d


def implicit_deriv(M, mode, expr, kb, K):
    C = M.compiled(mode)
    Z = C["Z"]
    args = (M.k,) + Z
    ek = M._lam(args, sp.diff(expr, M.k))
    ez = [M._lam(args, sp.diff(expr, zz)) for zz in Z]
    JZ = arb_mat([[M.A_(v) for v in row] for row in C["J"](kb, *K)])
    Fk = arb_mat([[-M.A_(v)] for v in C["Fk"](kb, *K)])
    dZ = JZ.solve(Fk)
    return M.A_(ek(kb, *K)) + sum(
        (M.A_(ez[j](kb, *K)) * dZ[j, 0] for j in range(len(Z))), arb(0)
    )


def krawczyk_ball(M, k0, k1, mode, rmin=0.0):
    from boxes import ball

    C = M.compiled(mode)
    N = len(C["Z"])
    km = (mpf(k0) + mpf(k1)) / 2
    kma = M.to_arb(km)
    kb = ball(k0, k1)
    z0a = [M.to_arb(v) for v in M.point(km, mode)]
    Jm = C["J"](kma, *z0a)
    Mf = np.linalg.inv(
        np.array([[float(M.A_(Jm[i][j]).mid()) for j in range(N)] for i in range(N)])
    )
    Mm = arb_mat([[arb(float(Mf[i, j])) for j in range(N)] for i in range(N)])
    dk = kb - kma
    MF0 = Mm * arb_mat([[M.A_(v)] for v in C["F"](kma, *z0a)])
    MFk = Mm * arb_mat([[M.A_(v)] for v in C["Fk"](kb, *z0a)])
    MF = [MF0[i, 0] + MFk[i, 0] * dk for i in range(N)]
    I = arb_mat([[arb(int(i == j)) for j in range(N)] for i in range(N)])
    for rr in [
        r
        for r in (1e-14, 3e-14, 1e-13, 3e-13, 1e-12, 1e-10, 1e-9, 1e-8, 1e-7)
        if r >= rmin
    ]:
        rad = arb(0, rr)
        Zb = [z0a[i] + rad for i in range(N)]
        JZ = arb_mat([[M.A_(v) for v in row] for row in C["J"](kb, *Zb)])
        Cm = I - Mm * JZ
        Kk = [
            z0a[i] - MF[i] + sum((Cm[i, j] * rad for j in range(N)), arb(0))
            for i in range(N)
        ]
        if all((Kk[i] - z0a[i]).abs_upper() < rr for i in range(N)):
            return kb, Kk, z0a, rr
    return kb, None, z0a, None


def sign_at(i, which, kf):
    mode = i - 1 if which == "o" else i
    M = mod(mode)
    f = M._lam((M.k,) + M.compiled(mode)["Z"], qexpr(i, which))
    kb, kma, K, z0 = M.krawczyk(kf, kf, mode)
    return M.A_(f(kma, *K))


def deriv_on(i, which, k0, k1):
    mode = i - 1 if which == "o" else i
    M = mod(mode)
    kb, kma, K, z0 = M.krawczyk(k0, k1, mode)
    return None if K is None else implicit_deriv(M, mode, qexpr(i, which), kb, K)


# relaxed checks on the window, each tied to the switch sign by an identity recorded beside it (filled from the runs)
# Each relaxed check is the switch quantity or has its sign on its side of k* by the identity beside it.
#  12 out (mode 11): escape row (E, E, U2) valid while Po12 <= 0 (flag Po12_ok; mid4_escape)
#  12 in: b1 = b2 = (1/s - 1) tan Hh, unit = r2 - r1 = 2 Hh, all of the sign of sH = Pn12 (|Hh| < pi/2)
#  13 out (mode 12): the gap test |S|^2 - 1 = (2/s^2) tan((L - P)/2) Po13 (lower relax crit13)
#  13 in: K0-K1 = (K1 - K0).e_Z1 = Pn13
#  14 out (mode 13): X2 needs s b2 >= (1 - s) tan((Z1 - L)/2) = (1 - s) u0, i.e. Po14 <= 0 (flag Po14_ok)
#  14 in: B*arc = Z2 - Z1, sign of cos Z1 - cos Z2 = Pn14 (CHECK range)
#  15 out (mode 14): U2arc = I - r2 = L - P = ap(u0), Z1 - D = ap(u0) + 4 atan u0, L - P = ap(u0); lower xi overlap 2 = r2 - (W - Z1) = Z1 - L = 2 atan u0 (L = W - r2); K0-B* = (1 - s) sin dl - s b2 cos dl = (1 - s) u0 (s b2 = (1 - s) u0, dl = 2 atan u0); b2 = (1/s
#      - 1) u0; u0 = tan((P - D)/2) of the sign of -(cos P - cos D) = -Po15 (CHECK range)
#  15 in: X4 needs D - P >= 0, sign of cos P - cos D = Pn15 (flag Pn15_ok, CHECK range); lower xi overlap 2 =
#      r2 - (W - Z1) = D - P
#  16 out (mode 15): BVarc = C - X, sign of -(cos C - cos X) = -Po16 (CHECK range)
#  16 in: X5 needs v2 >= u (= tan((C - a0)/2), X = C): Pn16 (flag Pn16_ok); its end tie at C includes Y
#      ((Y - K1).n_C = 0)
#  17 out (mode 16): U3arc = r1 - F = a0 - R = ap(u), C - Z2 = ap(u) + 4 atan u, a0 - R; lower Ra nonneg
#      (X - a0 = 2 atan u, a0 - R = ap(u)), gap Z2 R (R - Z2 = 2 atan u); b1 = (1 - s) u/s, B*-K1 = (1 - s) u (as K0-B*), u = -Po17; lower xi overlap = W - Z2 - r1 = R -
#      Z2 = 2 atan u (R = W - r1, Z2 = R - 2 atan u)
#  17 in: lower xi overlap W - Z2 - r1 = R - C = 2 atan u, u = Pn17
#  18 out (mode 17): B*arc = Z2 - Z1 = C - D, sign of -(cos C - cos D) = -Po18 (CHECK range)
#  18 in: X4's normal excess nu = (Tr - K0).n_D = Pn18 (flag Pn18_ok), also in X6 (unit, E', Y) on [D, R]
RELAX_O = {12: set(), 13: set(), 14: set(), 15: {"K0-B*", "b2", "U2arc", "Z1-D", "L-P"}, 16: {"BVarc", "C-X"},
           17: {"b1", "B*-K1", "U3arc", "C-Z2", "a0-R"},
           18: {"B*arc", "C-D"}}
RELAX_N = {12: {"b1", "b2", "unit"}, 13: {"K0-K1"}, 14: {"B*arc", "Z2-Z1"}, 15: set(), 16: set(), 17: set(), 18: set()}
FLAGS_O = {12: {"Po12_ok"}, 14: {"Po14_ok"}}
FLAGS_N = {15: {"Pn15_ok"}, 16: {"Pn16_ok"}, 18: {"Pn18_ok"}}
LREL_O = {13: {"crit13"}, 15: {"xi overlap 2", "PL nonneg"}, 17: {"xi overlap", "Ra nonneg", "gap Z2 R"}}
# names >= 0 for k >= k* on the incoming side (b1 = b2 = (1/s - 1) tan Hh, sH = Pn12 >= 0 past k*): used only
# as the sign hypothesis of the escape excess rows
NONNEG_N = {12: {"b1", "b2"}}
# and on the outgoing side for k <= k*: 15 (mode 14) b2 = (1/s - 1) u0 and P - D = 2 atan u0, u0 of the sign of
# -Po15 (CHECK range); 17 (mode 16) b1 = (1 - s) u / s, u = -Po17
NONNEG_O = {15: {"b2", "P-D"}, 17: {"b1", "C-a0"}}  # 17: C - a0 = X - a0 = 2 atan u (X = C)


def _q3_13():
    ex = mod(13).system(13)[5]
    return ex["s"] * ex["b1"] - (1 - ex["s"]) * sp.tan((ex["R"] - ex["Z1"]) / 2)


# auxiliary quantities of the outgoing mode that vanish at k* with the switch quantity (by the identification of
# the two systems at k*: in 14 at k*, Z2 = Z1, s b1 = (1 - s) u, R - Z2 = 2 atan u) and are shown here to be
# monotone over the window, so they keep their sign on [BR, k*]: (expression, required derivative sign, flag)
AUX_O = {14: (_q3_13, -1, "X3_13_ok")}
LREL_N = {15: {"xi overlap 2"}, 17: {"xi overlap"}}
# cos a - cos b has the sign of b - a when (a + b)/2 in (0, pi) and |a - b| < pi: checked on every box
CHECK = {("n", 14): ("Z1", "Z2"), ("o", 15): ("P", "D"), ("n", 15): ("P", "D"), ("o", 16): ("C", "X"),
         ("o", 18): ("C", "D")}


def box_relaxed(k0, k1, mode, relax, flags=(), lrel=(), check=None, nonneg=()):
    M = mod(mode)
    st, gm, gb = M.enclose(k0, k1, mode, relax)
    if st != "ok":
        return st
    gb["_nonneg"] = set(nonneg)
    for fl in flags:
        gb[fl] = gm[fl] = True
    if check is not None:
        a_, b_ = gb[check[0]], gb[check[1]]
        if not ((a_ + b_) / 2 > 0 and (a_ + b_) / 2 < arb.pi() and (a_ - b_).abs_upper() < arb.pi().lower()):
            return "cos range"
    if mode == 11:
        if not (gb["ans"] < mpf("2.18")):
            return "ans"
        r = ME.escape(gb, mode)
        if r != "ok":
            return "escape " + r
        r = ML.lower_box(mode, gm, gb, relax=lrel)
        return "ok" if r == "ok" else "lower " + r
    if not (gb["ans"] < mpf("2.14")):
        return "ans"
    r = IE.escape(gb, mode)
    if r != "ok":
        return "escape " + r
    r = IL.lower_box(mode, gm, gb, relax=lrel)
    return "ok" if r == "ok" else "lower " + r


def cover_relaxed(k0, k1, mode, relax, flags=(), lrel=(), check=None, w0=mpf("1e-10"), nonneg=()):
    n, bad, stack, x = 0, [], [], k0
    while x < k1:
        y = min(x + w0, k1)
        stack.append((x, y))
        x = y
    stack.reverse()
    while stack:
        a, b = stack.pop()
        r = box_relaxed(a, b, mode, relax, flags, lrel, check, nonneg)
        if r == "ok":
            n += 1
        elif b - a > mpf("1e-17"):
            m = (a + b) / 2
            stack += [(m, b), (a, m)]
        else:
            bad.append((mp.nstr(a, 22), mp.nstr(b, 22), r))
            if len(bad) > 3:
                break
    return n, bad


RMIN_N = {}


def window(i, parts=("ends", "ball", "out", "in")):
    o, n = i - 1, i
    b0 = mpf(BR[i])
    hi = b0 + W9
    b = b0 - WLO.get(i, 0)
    rep = {"lo": mp.nstr(b, 15)}
    if "ends" in parts:
        e = [
            sign_at(i, "o", b),
            sign_at(i, "o", hi),
            sign_at(i, "n", b),
            sign_at(i, "n", hi),
        ]
        rep["Po ends"], rep["Pn ends"] = (
            [e[0].str(5), e[1].str(5)],
            [e[2].str(5), e[3].str(5)],
        )
        rep["okends"] = bool(e[0] < 0 < e[1] and e[2] < 0 < e[3])
        do, dn = deriv_on(i, "o", b, hi), deriv_on(i, "n", b, hi)
        rep["Po'"] = do.str(5) if do is not None else None
        rep["Pn'"] = dn.str(5) if dn is not None else None
        rep["okder"] = bool(do is not None and dn is not None and do > 0 and dn > 0)
    k1, k2 = b, hi
    for _ in range(70):
        m = (k1 + k2) / 2
        v = sign_at(i, "o", m)
        if v < 0:
            k1 = m
        elif v > 0:
            k2 = m
        else:
            break
    rep["k*"] = [mp.nstr(k1, 25), mp.nstr(k2, 25)]
    if "ball" in parts:
        Mo, Mn = mod(o), mod(n)
        kb, Ko, zo, rro = krawczyk_ball(Mo, k1, k2, o)
        kbn, Kn, zn, rrn = krawczyk_ball(Mn, k1, k2, n, rmin=RMIN_N.get(i, 1e-12))
        okball = False
        if Ko is not None and Kn is not None:
            mp_ = mapping(i)
            args = (Mo.k,) + tuple(Mo.compiled(o)["Z"])
            okball = True
            for zz, cen in zip(Mn.compiled(n)["Z"], zn):
                val = Mo.A_(Mo._lam(args, sp.sympify(mp_[zz]))(kb, *Ko))
                if not ((val - cen).abs_upper() < rrn):
                    okball = False
                    rep.setdefault("not contained", []).append(str(zz))
        rep["contained"] = okball
        rep["radii"] = [rro, rrn]
    if "out" in parts:
        flo = set(FLAGS_O.get(i, ()))
        if i in AUX_O:
            fn, sg, fl = AUX_O[i]
            Mo = mod(o)
            kb_, kma_, K_, z0_ = Mo.krawczyk(b, k2, o)
            d = None if K_ is None else implicit_deriv(Mo, o, fn(), kb_, K_)
            rep["aux"] = [fl, d.str(5) if d is not None else None]
            if d is not None and ((sg < 0 and d < 0) or (sg > 0 and d > 0)):
                flo.add(fl)
            else:
                rep["aux_fail"] = fl
        rep["outgoing"] = cover_relaxed(
            b, k2, o, RELAX_O[i], flo, LREL_O.get(i, ()), CHECK.get(("o", i)), nonneg=NONNEG_O.get(i, ())
        )
    if "in" in parts:
        rep["incoming"] = cover_relaxed(
            k1, hi, n, RELAX_N[i], FLAGS_N.get(i, ()), LREL_N.get(i, ()), CHECK.get(("n", i)), nonneg=NONNEG_N.get(i, ())
        )
    rep["ok"] = bool(
        rep.get("okends")
        and rep.get("okder")
        and rep.get("contained")
        and "outgoing" in rep
        and not rep["outgoing"][1]
        and "incoming" in rep
        and not rep["incoming"][1]
        and "aux_fail" not in rep
    )
    return rep


if __name__ == "__main__":
    OUT = "ins_switch.json"
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for i in [int(x) for x in sys.argv[1:]] or range(12, 19):
        if str(i) in res and res[str(i)].get("ok"):
            continue
        res[str(i)] = window(i)
        json.dump(res, open(OUT, "w"), indent=1, default=str)
        print(i, res[str(i)], flush=True)
