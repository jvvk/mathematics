"""Claude: the six mode changes of middle.md (k01, k12, k23, k45, k56, k67), own code.
Each change A -> B has a parameter pA of mode A (valid side pA >= 0) and pB of mode B (valid side pB >= 0):
  0->1  pA = K = 2u - sp              pB = n
  1->2  pA = e1 = 2cx + nu - 1        pB = J
  2->3  pA = cos a - cos b            pB = (M - L).n_b
  4->5  pA = c[(2X+kH)sin g + k(X+x)cos g] - 1      pB = cos a - cos b
  5->6  pA = cos d - cos j            pB = (T - M).n_d - 1   (T = (0, h), M as in mode 4)
  6->7  pA = 1 - cos d - q p          pB = z
For each change, with k* the numerical zero of pA, kL = end of the mode A sweep (RANGES - TAU), kR = start of the
mode B sweep, kAu = k* + 1e-13, kBd = k* - 1e-13:
1. signs: pA(kL) > 0, pA(kBd) > 0, pA(kAu) < 0; pB(kBd) < 0, pB(kR) > 0 (point Krawczyk enclosures);
2. monotone: pA' < 0 on [kL, kAu], pB' > 0 on [kBd, kR] (implicit dZ/dk on the box enclosure). So pA has one zero
   kA in (kBd, kAu) and pA > 0 on [kL, kA); pB has one zero kB in (kBd, kR) and pB > 0 on (kB, kR];
3. coincidence: (sympy) pA = 0 forces a substitution (pre) under which every mode B equation and pB, evaluated at
   the mapped mode A point, is a combination of the mode A equations (coincidence()); the mapped mode A enclosure on
   [kBd, kAu] lies in the mode B Krawczyk uniqueness ball there. So at kA the mapped root is the mode B root and
   pB(kA) = 0: kB = kA. (For 4->5 the direction is mode 4 -> mode 5 with n = n*(k, g) from the linear pA.)
4. window boxes: mode A on [kL, kAu] (last box [k* - 1e-9, kAu], midpoint on the valid side), mode B on
   [kBd, kR] (first box [kBd, k* + 1e-9]); enclosure, lower bound, escape, pieces, Esc < 2.18, with exactly the
   tests decided by the parameter's sign relaxed (RELAX below), each tied to it by a proved identity:
     K rule = pA0;  piece g of mode 1 = n;  near cut mode 1 = e1, 3 = pB, 4 = pA, 6 = pB (mid_escape_sym.near_identities);
     J mass = pB2;  span L / A / M = b - a / b - a / j - d (same sign as the cosine differences on (0, pi));
     mode 6 full sum = (1 - pA6, 0) (mid_identities.mode6_full_sum);  piece zero of mode 7 = 2z.
Usage: python3 mid_switch.py [sym]  (sym: rerun the sympy part; cached in mid_switch_sym.json)"""

import json
import os
import sys

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat
from mpmath import findroot, mp, mpf

import mid_cons as MC
import mid_escape as MX
import mid_kraw as MK
import mid_lower as ML
from mid_sweep import ORD, TAU
from thin_kraw import A_

mp.dps = 45
k, s, c, q, t = MK.k, MK.s, MK.c, MK.q, MK.t
b, n, g, d, a, j = MK.b, MK.n, MK.g, MK.d, MK.a, MK.j
u_, w_ = sp.cos(b + t), sp.sin(b + t)
SYS = {}


def system(m):
    if m not in SYS:
        SYS[m] = MK.system(m)
    return SYS[m]


def ex(m):
    return system(m)[3]


def M4(e):
    Kk = c * e["x"] + s * e["H"]
    return (-c * Kk - s * s * e["X"], s * Kk - q * e["X"])


def params():
    e3, e6 = ex(3), ex(6)
    PA = {
        0: ex(0)["K"],
        1: ex(1)["e1"],
        2: sp.cos(a) - sp.cos(b),
        4: c
        * (
            (2 * ex(4)["X"] + k * ex(4)["H"]) * sp.sin(g)
            + k * (ex(4)["X"] + ex(4)["x"]) * sp.cos(g)
        )
        - 1,
        5: sp.cos(d) - sp.cos(j),
        6: 1 - sp.cos(ex(6)["d"]) - q * ex(6)["p"],
    }
    PB = {
        1: n,
        2: ex(2)["J"],
        3: (e3["Mx"] - e3["Lx"]) * sp.sin(b) + (e3["My"] - e3["Ly"]) * sp.cos(b),
        5: sp.cos(a) - sp.cos(b),
        6: -M4(e6)[0] * sp.sin(d) + (e6["h"] - M4(e6)[1]) * sp.cos(d) - 1,
        7: sp.sympify(ex(7)["z"]),
    }
    return PA, PB


CHANGES = [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (6, 7)]
# relaxed tests per (mode A, mode B) side: (lower relax, escape RELAX, pieces relax)
RELAX = {
    (0, 1): {"A": ({"K"}, set(), set()), "B": (set(), set(), {"g"})},
    (1, 2): {"A": (set(), {"near"}, set()), "B": ({"J", "J tail"}, set(), set())},
    (2, 3): {
        "A": (set(), {"span L", "row order"}, set()),
        "B": (set(), {"near"}, set()),
    },
    (4, 5): {
        "A": (set(), {"near"}, set()),
        "B": (set(), {"span A", "row order"}, set()),
    },
    (5, 6): {
        "A": (set(), {"span M", "row order"}, set()),
        "B": (set(), {"near"}, set()),
    },
    (6, 7): {"A": ({"full"}, set(), set()), "B": (set(), set(), {"zero"})},
}


# ---------------------------------------------------------------- sympy part
def jobs():
    PA, PB = params()
    e5 = ex(5)
    nstar = sp.solve(sp.Eq(PA[4], 0), n)
    assert len(nstar) == 1
    acos6 = sp.acos((sp.cos(d) - q * sp.sin(d) / c**2) / 2)
    # (A, B, pre on A vars, map B var -> A expr, include pA in the base)
    return (
        [
            (0, 1, {}, {b: b, n: 0, d: d, a: a}, True),
            (1, 2, {n: u_ / (w_ * (1 + w_))}, {b: b, d: d, a: a}, False),
            (2, 3, {a: b}, {b: b, n: u_ / (w_ * (1 + w_)), d: d}, False),
            (4, 5, {n: nstar[0]}, {a: g, b: g, d: d, j: b}, False),
            (5, 6, {j: d, a: acos6}, {b: b, d: d}, False),
            (6, 7, {d: 2 * t}, {b: b}, False),
        ],
        PA,
        PB,
    )


def is_zero(e):
    import mid_escape_sym as SYM

    e = sp.sympify(e)
    return e == 0 or sp.simplify(sp.expand_trig(e)) == 0 or SYM.is_zero(e)


def coincidence():
    """for each change: every mode B equation and pB at the mapped point minus an explicit combination of the
    mode A equations (after pre) is identically zero; multipliers found by a numerical filter, proved by sympy."""
    import itertools

    J, PA, PB = jobs()
    out = {}
    for mA, mB, pre, mp_, with_pa in J:
        mp_ = {kk: sp.sympify(v) for kk, v in mp_.items()}
        base = [sp.sympify(e).xreplace(pre) for e in system(mA)[1]] + (
            [PA[mA]] if with_pa else []
        )
        tg = [sp.sympify(e).xreplace(mp_) for e in system(mB)[1]] + [
            sp.sympify(PB[mB]).xreplace(mp_)
        ]
        res = []
        if (mA, mB) == (5, 6):
            # z and pB need non-constant multipliers: (T5 - F).n_d = F5[0] - F5[1] at j = d, T6 = F + r(-cos d, sin d)
            den = c**2 * sp.sin(d) - q * sp.cos(d)
            res.append(("eq0", is_zero(tg[0] - base[2])))
            res.append(("z", is_zero(tg[1] + c**2 * (base[0] - base[1]) / den)))
            res.append(
                (
                    "pB",
                    is_zero(
                        tg[2] - base[1] - sp.sin(d) * c**2 * (base[0] - base[1]) / den
                    ),
                )
            )
            res.append(("pre eq3 == 0", is_zero(base[3])))
            out[f"{mA}->{mB}"] = res
            continue
        import random

        random.seed(7)
        Zs = system(mA)[0]
        pt = {z: sp.Float(random.uniform(0.4, 1.3), 30) for z in Zs}
        pt[k] = sp.Float(random.uniform(0.28, 0.46), 30)
        cands = [
            sp.sympify(x)
            for x in (
                0,
                1,
                -1,
                2,
                -2,
                sp.Rational(1, 2),
                -sp.Rational(1, 2),
                k,
                -k,
                k / 2,
                -k / 2,
            )
        ]
        bv = [sp.N(e.subs(pt), 30) for e in base]
        cv = [sp.N(x.subs(pt), 30) for x in cands]
        for i, T in enumerate(tg):
            Tv = sp.N(T.subs(pt), 30)
            found = None
            for idx in itertools.product(range(len(cands)), repeat=len(base)):
                if abs(Tv - sum(cv[l] * e for l, e in zip(idx, bv))) > 1e-20:
                    continue
                if is_zero(T - sum(cands[l] * e for l, e in zip(idx, base))):
                    found = [str(cands[l]) for l in idx]
                    break
            res.append((i, found))
        out[f"{mA}->{mB}"] = res
    # pre justifications (identities; the sign / range conditions are checked on boxes in run())
    PA_ = PA
    out["pre 1->2: w e1 = 1 - w - n u w"] = is_zero(
        w_ * PA_[1] - (1 - w_ - n * u_ * w_)
    )
    out["pre 1->2: (1 - w)/(u w) = u/(w(1 + w))"] = is_zero(
        (1 - w_) / (u_ * w_) - u_ / (w_ * (1 + w_))
    )
    out["pre 4->5: pA4 linear in n"] = sp.degree(sp.expand(PA_[4]), n) == 1
    out["pre 6->7: pA6 = 2 sin(d/2)(sin(d/2) - k cos(d/2))"] = is_zero(
        PA_[6] - 2 * sp.sin(d / 2) * (sp.sin(d / 2) - k * sp.cos(d / 2))
    )
    # relaxation identities
    import mid_escape_sym as SYM
    import mid_identities as MI

    out["near identities"] = SYM.near_identities()
    out["mode 6 full sum"] = {kk: list(v) for kk, v in MI.mode6_full_sum().items()}
    Z1, _, e1, P1, arcs1 = SYM.geometry(1)
    A1 = SYM.angles(1, e1)
    out["piece g of mode 1 = n"] = is_zero(
        SYM.seg_length(P1, arcs1, A1, "g", "F", "E") - e1["n"]
    )
    Z7, _, e7, P7, arcs7 = SYM.geometry(7)
    A7 = SYM.angles(7, e7)
    out["piece zero of mode 7 = 2z"] = is_zero(
        SYM.seg_length(P7, arcs7, A7, "zero", "Zl", "Zr") - 2 * e7["z"]
    )
    return out


def sym_ok(o):
    for kk, v in o.items():
        if isinstance(v, list) and kk[0].isdigit():
            if not all((x[1] is not None and x[1] is not False) for x in v):
                return False
        elif isinstance(v, dict):
            for vv in v.values():
                if vv is not True and not (
                    isinstance(vv, list)
                    and vv[0] is not None
                    and vv[1] is not None
                    and vv[2]
                ):
                    return False
        elif v is not True:
            return False
    return True


# ---------------------------------------------------------------- interval part
def lam(m, e):
    return sp.lambdify((k,) + system(m)[0], e, modules=[MK.ARB])


def at_point(m, kk, e):
    kb, kma, K, z0, rr = MK.krawczyk(kk, kk, m)
    assert K is not None, ("point enclosure", m, kk)
    return A_(lam(m, e)(kb, *K)), K


def deriv(m, e, k0, k1):
    """enclosure of d e(k, Z(k))/dk on [k0, k1]."""
    C = MK.compiled(m)
    Z = C["Z"]
    N = len(Z)
    kb, kma, K, z0, rr = MK.krawczyk(k0, k1, m)
    assert K is not None
    JZ = arb_mat([[A_(v) for v in row] for row in C["J"](kb, *K)])
    Fk = arb_mat([[-A_(v)] for v in C["Fk"](kb, *K)])
    sol = JZ.solve(Fk)
    dz = [sol[i, 0] for i in range(N)]
    fk = lam(m, sp.diff(e, k))
    fz = [lam(m, sp.diff(e, z)) for z in Z]
    return A_(fk(kb, *K)) + sum((A_(fz[i](kb, *K)) * dz[i] for i in range(N)), arb(0))


def monotone(m, e, k0, k1, sign, parts=8):
    ks = [k0 + (k1 - k0) * i / parts for i in range(parts + 1)]
    for x, y in zip(ks, ks[1:]):
        dv = deriv(m, e, x, y)
        if not ((dv < 0) if sign < 0 else (dv > 0)):
            return False
    return True


def kstar(mA, pA):
    lo, hi = (
        mpf(MC.RANGES[mA][1]),
        mpf(MC.RANGES[{0: 1, 1: 2, 2: 3, 4: 5, 5: 6, 6: 7}[mA]][0]),
    )
    f = sp.lambdify((k,) + system(mA)[0], pA, "mpmath")
    return findroot(lambda kk: f(kk, *MK.point(kk, mA)), (lo, hi), solver="anderson")


def mapped_inside(mA, mB, pre, mp_, k0, k1):
    """mapped mode A enclosure on [k0, k1] inside the mode B Krawczyk uniqueness ball on [k0, k1]."""
    kbA, _, KA, _, _ = MK.krawczyk(k0, k1, mA)
    kbB, _, KB, z0B, rrB = MK.krawczyk(k0, k1, mB)
    if KA is None or KB is None:
        return False
    for i, zb in enumerate(system(mB)[0]):
        e = sp.sympify(
            mp_[zb]
        )  # in mode A variables; pre is used only for the equations
        v = A_(lam(mA, e)(kbA, *KA)) if not sp.sympify(e).is_number else arb(float(e))
        if not bool((v - z0B[i]).abs_upper() < rrB):
            return False
    return True


def box(m, x, y, rel):
    lrel, xrel, prel = rel
    enc = MK.enclose(x, y, m)
    if enc is None:
        return "enclosure"
    r = ML.lower_box(x, y, m, enc=enc, relax=tuple(lrel))
    if r != "ok":
        return "lower " + r
    MX.RELAX = set(xrel)
    try:
        r = MX.escape(enc[1], m, enc[0])
    finally:
        MX.RELAX = set()
    if r != "ok":
        return "escape " + r
    r = MX.pieces(enc[1], m, relax=tuple(prel))
    if r != "ok":
        return r
    if not (enc[1]["Esc"] < ORD):
        return "Esc"
    return "ok"


def cover(m, pts, rel, depth=12):
    """boxes between consecutive pts (bisected on failure); returns (n ok, fails)."""
    stack = [(x, y, 0) for x, y in zip(pts, pts[1:])][::-1]
    n_ok, fails = 0, []
    while stack:
        x, y, dp = stack.pop()
        r = box(m, x, y, rel)
        if r == "ok":
            n_ok += 1
        elif dp < depth:
            mm = (x + y) / 2
            stack += [(mm, y, dp + 1), (x, mm, dp + 1)]
        else:
            fails.append((float(x), float(y), r))
            if len(fails) > 5:
                break
    return n_ok, fails


def run_change(mA, mB, pre, mp_, PA, PB):
    o = {}
    ks = kstar(mA, PA[mA])
    o["k*"] = mp.nstr(ks, 25)
    kL = mpf(MC.RANGES[mA][1]) - TAU
    kR = mpf(MC.RANGES[mB][0]) + TAU
    kAu, kBd = ks + mpf("1e-13"), ks - mpf("1e-13")
    kAm, kBm = ks - mpf("1e-9"), ks + mpf("1e-9")
    pa = lambda kk: at_point(mA, kk, PA[mA])[0]
    pb = lambda kk: at_point(mB, kk, PB[mB])[0]
    o["pA(kL) > 0"] = bool(pa(kL) > 0)
    o["pA(kBd) > 0"] = bool(pa(kBd) > 0)
    o["pA(kAu) < 0"] = bool(pa(kAu) < 0)
    o["pB(kBd) < 0"] = bool(pb(kBd) < 0)
    o["pB(kR) > 0"] = bool(pb(kR) > 0)
    o["pA' < 0 on [kL, kAu]"] = monotone(mA, PA[mA], kL, kAu, -1)
    o["pB' > 0 on [kBd, kR]"] = monotone(mB, PB[mB], kBd, kR, +1)
    o["mapped A inside B uniqueness ball on [kBd, kAu]"] = mapped_inside(
        mA, mB, pre, mp_, kBd, kAu
    )
    # range conditions behind the pre substitutions, on the A enclosure of [kL, kAu]
    kb, _, K, _, _ = MK.krawczyk(kL, kAu, mA)
    G = dict(zip([str(z) for z in system(mA)[0]], K))
    zero_pi = lambda v: bool(v > 0) and bool(v < arb.pi())
    if (mA, mB) == (1, 2):
        o["pre: u w != 0"] = bool(A_(lam(1, u_ * w_)(kb, *K)) != 0) and not A_(
            lam(1, u_ * w_)(kb, *K)
        ).contains(0)
    if (mA, mB) == (2, 3):
        o["pre: a, b in (0, pi)"] = zero_pi(G["a"]) and zero_pi(G["b"])
    if (mA, mB) == (4, 5):
        dn = A_(lam(4, sp.diff(PA[4], n))(kb, *K))
        o["pre: d pA4 / dn != 0"] = not dn.contains(0)
    if (mA, mB) == (5, 6):
        o["pre: a, d, j in (0, pi)"] = all(zero_pi(G[x]) for x in ("a", "d", "j"))
    if (mA, mB) == (6, 7):
        o["pre: d in (0, pi)"] = zero_pi(G["d"])
    # window boxes
    nA = 8
    ptsA = [kL + (kAm - kL) * i / nA for i in range(nA + 1)] + [kAu]
    ptsB = [kBd, kBm] + [kBm + (kR - kBm) * i / nA for i in range(1, nA + 1)]
    o["A boxes"] = cover(mA, ptsA, RELAX[(mA, mB)]["A"])
    o["B boxes"] = cover(mB, ptsB, RELAX[(mA, mB)]["B"])
    return o


def run(sym=False):
    J, PA, PB = jobs()
    SF = "mid_switch_sym.json"
    if sym or not os.path.exists(SF):
        so = coincidence()
        json.dump(so, open(SF, "w"), indent=1, default=str)
    so = json.load(open(SF))
    out = {"sympy": so, "sympy ok": sym_ok(so)}
    for mA, mB, pre, mp_, _ in J:
        r = run_change(mA, mB, pre, mp_, PA, PB)
        out[f"{mA}->{mB}"] = r
        print(f"{mA}->{mB}", {kk: v for kk, v in r.items()}, flush=True)
    ok = out["sympy ok"] and all(
        all(v is True for kk, v in r.items() if kk not in ("k*", "A boxes", "B boxes"))
        and not r["A boxes"][1]
        and not r["B boxes"][1]
        for kk_, r in out.items()
        if "->" in kk_
    )
    out["ALL"] = ok
    json.dump(out, open("mid_switch.json", "w"), indent=1, default=str)
    print("sympy ok", out["sympy ok"], "ALL", ok)
    return out


if __name__ == "__main__":
    run(sym="sym" in sys.argv[1:])


def controls():
    """each must come out True (the check rejects a wrong variant):
    no relaxation: the straddling box of each side fails; map + 1e-6 in one B variable leaves the uniqueness ball;
    k* taken 1e-11 too low: pA there is still > 0, so 'pA(kAu) < 0' fails."""
    J, PA, PB = jobs()
    out = {}
    for mA, mB, pre, mp_, _ in J:
        ks = kstar(mA, PA[mA])
        none = (set(), set(), set())
        out[f"{mA}->{mB} A straddle without relax fails"] = box(mA, ks - mpf("1e-9"), ks + mpf("1e-13"), none) != "ok"
        out[f"{mA}->{mB} B straddle without relax fails"] = box(mB, ks - mpf("1e-13"), ks + mpf("1e-9"), none) != "ok"
        zb0 = system(mB)[0][0]
        bad = dict(mp_)
        bad[zb0] = sp.sympify(bad[zb0]) + sp.Float("1e-6")
        out[f"{mA}->{mB} perturbed map rejected"] = not mapped_inside(mA, mB, pre, bad, ks - mpf("1e-13"), ks + mpf("1e-13"))
        out[f"{mA}->{mB} low k* rejected"] = not bool(at_point(mA, ks - mpf("1e-11"), PA[mA])[0] < 0)
    print(out, "ALL", all(out.values()))
    return out
