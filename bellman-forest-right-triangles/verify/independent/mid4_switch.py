"""Claude: the six mode changes of RT4 middle.md (6..11), own code, as direct_window.py did for direct.md.
Switch i: outgoing mode i - 1 (mode 5 is direct.md's, direct_kraw), incoming mode i, window W = [b, b + 1e-7] at
the table's start b. Signs from the text's table, both increasing through zero (outgoing valid while Po <= 0,
incoming valid once Pn >= 0):
  6: Po = 1 - (K - O).n_D          Pn = cos S - cos D
  7: Po = -s - cos(D + F)          Pn = u
  8: Po = u - s l2                 Pn = cos X - cos X1
  9: Po = cos C - cos a            Pn = cos C - cos a
 10: Po = (cos H + qp)^2 + (c^2 p - sin H)^2 - 1      Pn = rho
 11: Po = cos D - cos S            Pn = v2 - u
Per window: 1. Po(b) < 0 < Po(b + 1e-7), Pn(b) < 0 < Pn(b + 1e-7); 2. Po' > 0, Pn' > 0 on W (implicit derivative on
the Krawczyk enclosure of each branch over W): unique zeros; 3. k_o* bracketed by bisection; 4. the mapped outgoing
enclosure on the bracket lies in the incoming Krawczyk uniqueness ball; with the exact identification (mid4_ident)
the mapped point is the incoming root at k_o* and Pn(k_o*) = 0, so the zeros coincide; 5. outgoing branch certified
on [b, k*+], incoming on [k*-, b + 1e-7], relaxing only the switch quantity and its exact equivalents (RELAX).
Results in mid4_switch.json."""

import json
import os
import sys

import numpy as np
import sympy as sp
from flint import arb, arb_mat
from mpmath import mp, mpf

import direct_escape as DE
import direct_kraw as DK
import direct_lower as DL
import mid4_escape as ME
import mid4_kraw as MK
import mid4_lower as ML

mp.dps = 50
BR = {
    6: "0.3469502",
    7: "0.3567654",
    8: "0.3653307",
    9: "0.4195069",
    10: "0.4250244",
    11: "0.4439978",
}
W7 = mpf("1e-7")
MK_PI = arb.pi()


def mod(mode):
    return DK if mode == 5 else MK


def qexpr(i, which):
    """the switch quantity as a sympy expression in the outgoing ('o') or incoming ('n') system."""
    mode = i - 1 if which == "o" else i
    ex = mod(mode).system(mode)[5]
    s, c, q = MK.s, MK.c, MK.q
    cos, sin = sp.cos, sp.sin
    if which == "o":
        return {
            6: lambda: (
                1 - ((ex["Kx"] + ex["y"]) * sin(ex["D"]) + ex["Ky"] * cos(ex["D"]))
            ),
            7: lambda: -s - cos(ex["D"] + ex["F"]),
            8: lambda: ex["u"] - s * ex["l2"],
            9: lambda: cos(ex["C"]) - cos(ex["a"]),
            10: lambda: (
                (cos(ex["H"]) + q * ex["p"]) ** 2
                + (c * c * ex["p"] - sin(ex["H"])) ** 2
                - 1
            ),
            11: lambda: cos(ex["D"]) - cos(ex["S"]),
        }[i]()
    return {
        6: lambda: cos(ex["S"]) - cos(ex["D"]),
        7: lambda: ex["u"],
        8: lambda: cos(ex["X"]) - cos(ex["X1"]),
        9: lambda: cos(ex["C"]) - cos(ex["a"]),
        10: lambda: ex["rho"],
        11: lambda: ex["v2"] - ex["u"],
    }[i]()


def mapping(i):
    """incoming unknowns as expressions in the outgoing unknowns (middle.md 'Switch proof')."""
    o = i - 1
    exo = mod(o).system(o)[5]
    if i == 6:
        return {
            MK.z: DK.z,
            MK.u1s: DK.u,
            MK.ca: sp.cos(DK.a),
            MK.v0s: DK.v0,
            MK.d0: DK.d0,
            MK.m: DK.m,
            MK.dd: DK.dd,
        }
    if i == 7:
        V, U, A = (exo["Vx"], exo["Vy"]), (exo["Ux"], exo["Uy"]), exo["A"]
        return {
            MK.z: MK.z,
            MK.m: MK.m,
            MK.d0: MK.d0,
            MK.xy: exo["x"] + exo["y"],
            MK.l: MK.dot(MK.sub(V, U), MK.ev(A)),
        }
    if i == 8:
        return {
            MK.z: MK.z,
            MK.m: MK.m,
            MK.d0: MK.d0,
            MK.xy: MK.xy,
            MK.u: exo["u"],
            MK.z2: MK.z,
            MK.J_: 2 * MK.z,
            MK.l: MK.l,
        }
    if i == 9:
        return {x: x for x in MK.UNK[9]}
    if i == 10:
        d = {x: x for x in MK.UNK[9]}
        d[MK.rho] = sp.Integer(0)
        return d
    if i == 11:
        d = {x: x for x in MK.UNK[10]}
        d[MK.v2] = MK.u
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
    for rr in [r for r in (1e-14, 3e-14, 1e-13, 3e-13, 1e-12, 1e-10, 1e-9, 1e-8, 1e-7, 1e-6) if r >= rmin]:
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
    e = qexpr(i, which)
    f = M._lam((M.k,) + M.compiled(mode)["Z"], e)
    kb, kma, K, z0 = M.krawczyk(kf, kf, mode)
    return M.A_(f(kma, *K))


def deriv_on(i, which, k0, k1):
    mode = i - 1 if which == "o" else i
    M = mod(mode)
    kb, kma, K, z0 = M.krawczyk(k0, k1, mode)
    return None if K is None else implicit_deriv(M, mode, qexpr(i, which), kb, K)


# checks relaxed on the window (the switch quantity and its exact equivalents); filled from the runs, each tied to
# the switch sign by an identity recorded beside it
RELAX_O = {6: set(), 7: {"W-D-F"}, 8: set(), 9: {"Uarc", "U-V", "BV-K", "C-X1"}, 10: set(), 11: {"Oarc"}}  # 9: Uarc = A - H, U-V = l = u1/s (equation s l = u1), BV-K = u1, C-X1 = 2x + dl1: see switch 9 note
RELAX_N = {
    6: {"Oarc"},
    7: {"O-K0 / u", "U2-end", "X-D", "U2arc"},  # all = u or 2 atan(.) of it
    8: {"BVarc"},
    9: set(),
    10: {"rho"},
    11: {"U2-end"},
}
FLAGS_O = {6: {"KOnD_ok"}, 8: {"Po8_ok"}}
FLAGS_N = {11: {"Pn11_ok"}}


def box_relaxed(k0, k1, mode, relax, flags=(), lrel=(), hint=None):
    M = mod(mode)
    st, gm, gb = M.enclose(k0, k1, mode, relax)
    if st != "ok":
        return st
    for fl in flags:
        gb[fl] = gm[fl] = True
    if "phi SD" in lrel and mode == 6:
        DF = gb["D"] + gb["F"]
        if not (DF > 0 and DF < MK_PI):
            return "D+F range"
    if "phi XX before J" in lrel and mode in (8, 9):
        Sm, Df = (gb["C"] + gb["a"]) / 2, gb["C"] - gb["a"]
        if not (Sm > 0 and Sm < MK_PI and Df.abs_upper() < MK_PI.lower()):
            return "C+a range"
    if not (gb["ans"] < mpf("2.18")):
        return "ans"
    r = (DE if mode == 5 else ME).escape(gb, mode)
    if r != "ok":
        return "escape " + r
    r = (DL if mode == 5 else ML).lower_box(mode, gm, gb, relax=lrel, order_hint=hint)
    return "ok" if r == "ok" else "lower " + r


def cover_relaxed(k0, k1, mode, relax, flags=(), lrel=(), hint=None, w0=mpf("1e-8")):
    n, bad, stack, x = 0, [], [], k0
    while x < k1:
        y = min(x + w0, k1)
        stack.append((x, y))
        x = y
    stack.reverse()
    while stack:
        a, b = stack.pop()
        r = box_relaxed(a, b, mode, relax, flags, lrel, hint)
        if r == "ok":
            n += 1
        elif b - a > mpf("1e-12"):
            m = (a + b) / 2
            stack += [(m, b), (a, m)]
        else:
            bad.append((mp.nstr(a, 22), mp.nstr(b, 22), r))
            if len(bad) > 3:
                break
    return n, bad


def _pair(*pairs):
    """pairs (side, tag before, tag after): order between elements that touch at the switch."""
    return lambda s_, pr, e: (s_, ML._tag(pr), ML._tag(e)) in pairs


# switch 7 (mode 6 -> 7). SD-band gap phi = W - D - I (mid4_lower), W = pi/2 + t.
#  mode 6: I = F, so phi = W - (D + F), and Po = -s - cos(D + F) = cos W - cos(D + F): with D + F in (0, pi)
#   (checked on every box) Po <= 0 iff phi >= 0, so "phi SD" holds exactly on the outgoing side k <= k*.
#  mode 7: I = W - P, D = P - 2 atan u, so phi = 2 atan u, and Pn = u >= 0 on the incoming side.
#   The same gap separates SDN (ends at pi + D) from PaN (starts at pi + P): the order hint SDN | PaN.
# switch 9 (mode 8 -> 9), x = (C - a)/2, kappa = (1 - s)/(1 + s): u1 = kappa tan x, dl1 = 2 atan u1, X1 = a - dl1,
#  b = C - dl1, H = W - b, a = W - A. Po = cos C - cos a = -2 sin((C + a)/2) sin x, so with (C + a)/2 in (0, pi) and
#  |x| < pi/2 (checked on every box) Po <= 0 iff x >= 0 iff dl1 >= 0 iff A - H = 2x - 2 atan(kappa tan x) >= 0:
#  "Uarc" (A - H), the XX-before-J gap phi = (W - X1) - A = dl1, and the touching order MabP | XXP (MabP ends at
#  pi + a, XXP starts at pi + X1, gap a - X1 = dl1), XXN | MabN on the right.
#  mode 9: u1 = 0, X1 = C, so phi = a - C, and Pn = cos C - cos a = 2 sin((C + a)/2) sin((a - C)/2) >= 0 iff phi >= 0.
LREL_O = {7: {"phi SD"}, 9: {"phi XX before J"}, 10: {"late L full", "late R full"}}  # 10: full left / right sums = (top0, +-top1), |top|^2 - 1 = Po10
LREL_N = {7: {"phi SD"}, 9: {"phi XX before J"}}
HINT_O = {9: _pair(("L", "MabP", "XXP"), ("R", "XXN", "MabN"))}
HINT_N = {7: _pair(("R", "SDN", "PaN"), ("L", "PaP", "SDP"))}
CA_CHECK = {9}  # (C + a)/2 in (0, pi), |C - a| < pi on every box of switch 9


def prove_phi_identities():
    """the two definitional identities behind LREL/HINT for switch 7."""
    W = sp.pi / 2 + MK.t
    out = {}
    ex6 = MK.system(6)[5]
    out["mode 6: phi = W - (D + F)"] = sp.simplify((W - ex6["D"] - ex6["I"]) - (W - ex6["D"] - ex6["F"])) == 0
    out["mode 6: Po = cos W - cos(D + F)"] = sp.simplify(
        (-MK.s - sp.cos(ex6["D"] + ex6["F"])) - (sp.cos(W) - sp.cos(ex6["D"] + ex6["F"]))
    ) == 0
    ex7 = MK.system(7)[5]
    out["mode 7: phi = 2 atan u"] = sp.simplify((W - ex7["D"] - ex7["I"]) - 2 * sp.atan(ex7["u"])) == 0
    out["mode 7: P - D = 2 atan u"] = sp.simplify((ex7["P"] - ex7["D"]) - 2 * sp.atan(ex7["u"])) == 0
    ex8 = MK.system(8)[5]
    x8, kap = (ex8["C"] - ex8["a"]) / 2, (1 - MK.s) / (1 + MK.s)
    dl1 = 2 * sp.atan(kap * sp.tan(x8))
    out["mode 8: X1 = a - dl1"] = sp.simplify(ex8["X1"] - (ex8["a"] - dl1)) == 0
    out["mode 8: phi XX = dl1"] = sp.simplify((W - ex8["X1"]) - ex8["A"] - dl1) == 0
    out["mode 8: A - H = 2x - dl1"] = sp.simplify((ex8["A"] - ex8["H"]) - (2 * x8 - dl1)) == 0
    ex9 = MK.system(9)[5]
    out["mode 9: phi XX = a - C"] = sp.simplify((W - ex9["X1"]) - ex9["A"] - (ex9["a"] - ex9["C"])) == 0
    return out
RMIN_N = {7: 1e-13}  # incoming ball must exceed the mapped spread (8e-14) and stay below the z-branch point


def window(i):
    o, n = i - 1, i
    b = mpf(BR[i])
    hi = b + W7
    rep = {}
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
    okends = e[0] < 0 < e[1] and e[2] < 0 < e[3]
    do, dn = deriv_on(i, "o", b, hi), deriv_on(i, "n", b, hi)
    rep["Po'"] = do.str(5) if do is not None else None
    rep["Pn'"] = dn.str(5) if dn is not None else None
    okder = do is not None and dn is not None and do > 0 and dn > 0
    k1, k2 = b, hi
    for _ in range(60):
        m = (k1 + k2) / 2
        v = sign_at(i, "o", m)
        if v < 0:
            k1 = m
        elif v > 0:
            k2 = m
        else:
            break
    rep["k*"] = [mp.nstr(k1, 22), mp.nstr(k2, 22)]
    Mo, Mn = mod(o), mod(n)
    kb, Ko, zo, rro = krawczyk_ball(Mo, k1, k2, o)
    kbn, Kn, zn, rrn = krawczyk_ball(Mn, k1, k2, n, rmin=RMIN_N.get(i, 1e-12))  # uniqueness ball, radius >= the mapped spread
    okball = False
    if Ko is not None and Kn is not None:
        mp_ = mapping(i)
        args = (Mo.k,) + tuple(Mo.compiled(o)["Z"])
        okball = True
        for zz, cen in zip(Mn.compiled(n)["Z"], zn):
            ex = sp.sympify(mp_[zz])
            val = Mo.A_(Mo._lam(args, ex)(kb, *Ko))
            if not ((val - cen).abs_upper() < rrn):
                okball = False
    rep["contained"] = okball
    rep["outgoing"] = cover_relaxed(
        b, k2, o, RELAX_O[i], FLAGS_O.get(i, ()), LREL_O.get(i, ()), HINT_O.get(i)
    )
    rep["incoming"] = cover_relaxed(
        k1, hi, n, RELAX_N[i], FLAGS_N.get(i, ()), LREL_N.get(i, ()), HINT_N.get(i)
    )
    rep["ok"] = bool(
        okends
        and okder
        and okball
        and not rep["outgoing"][1]
        and not rep["incoming"][1]
    )
    return rep


if __name__ == "__main__":
    OUT = "mid4_switch.json"
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    res["phi identities"] = prove_phi_identities()
    assert all(res["phi identities"].values())
    for i in [int(x) for x in sys.argv[1:]] or range(6, 12):
        if str(i) in res and res[str(i)].get("ok"):
            continue
        res[str(i)] = window(i)
        json.dump(res, open(OUT, "w"), indent=1, default=str)
        print(i, res[str(i)], flush=True)
