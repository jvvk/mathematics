"""Claude: RT4 high.md "C, for .66156 <= k <= .663", own code.
C is the RT2-both main construction (same x, w, D, m, n, alpha, beta, root equation, C = 2[p + cA + s(beta - alpha)],
rt2b_lower.Q), so its certificates extend:
1. late-both lower bound (rt2b_lower.lower_box with EARLY = False: root bracketed, every domain inequality, all
   non-tight intervals inside the unit disc, path length = C) on [.66156, .663];
2. escape of the C path (rt2b_escape.check_box) on the same range;
3. switch: C - P < 0 on [.66156, .662644564] and C - P > 0 on [.662644565, .663] (adaptive k-boxes, root by
   Krawczyk in rt2b_lower.bracket), so min(C, P) = C below the bracket and P above it.
Control: the switch with P scaled by 1.0000001 must move (the sign test on the upper side fails near the bracket)."""

import json
import os

from flint import arb, ctx
from mpmath import mpf

import rt2b_escape as EM
from boxes import ball
import rt2b_lower as LM
from rt3_caps_upper import kadapt
from rt4_high_late import Pf

ctx.prec = 200
LO, HI = mpf("0.66156"), mpf("0.663")
KS0, KS1 = mpf("0.662644564"), mpf("0.662644565")


_SEED = {}


def hroot(kv):
    """root h of F(k, .) at 50 digits: secant from a seed interpolated on a cached 1e-4 grid of full scans (the seed
    only starts the iteration; the bracket below is certified by the signs of F)."""
    from mpmath import mp
    from rt2b_cons import quantities, solve

    kv = mp.mpf(kv)
    g0 = mp.floor(kv * 10000) / 10000
    for g in (g0, g0 + mp.mpf("0.0001")):
        key = mp.nstr(g, 8)
        if key not in _SEED:
            with mp.workdps(20):
                _SEED[key] = solve(g)
    a, b = _SEED[mp.nstr(g0, 8)], _SEED[mp.nstr(g0 + mp.mpf("0.0001"), 8)]
    h = a + (b - a) * (kv - g0) * 10000
    return mp.findroot(lambda z: quantities(kv, z)["F"], (h, h * (1 + mp.mpf("1e-6"))), solver="secant")


def bracket_hp(k0, k1):
    """root h of the C equation on a k-box: high-precision seeds (mpmath, 50 digits), sign change of F, then Q on the
    h-ball (F is strictly decreasing in h on the acute domain, high.md; rt2b_lower checks the sign pair)."""
    from mpmath import mp
    from rt2b_cons import solve

    kb = ball(k0, k1)
    with mp.workdps(50):
        h0, h1 = hroot(k0), hroot(k1)
        lo, hi = min(h0, h1), max(h0, h1)
        for pad in ("1e-30", "1e-25", "1e-20", "1e-16", "1e-15", "1e-14", "1e-13", "1e-12", "1e-10", "1e-9", "1e-8", "1e-7", "1e-6", "1e-5", "1e-4"):
            hl, hh = lo - mp.mpf(pad), hi + mp.mpf(pad)
            ql, qh = LM.Q(kb, arb(mp.nstr(hl, 45))), LM.Q(kb, arb(mp.nstr(hh, 45)))
            if ql is None or qh is None:
                continue
            if ql["F"] > 0 and qh["F"] < 0:
                q = LM.Q(kb, ball(hl, hh))
                if q is not None:
                    return kb, q
    return kb, None


def sign_box(k0, k1, sgn, pscale=arb(1)):
    kb, q = bracket_hp(k0, k1)
    if q is None:
        return "root"
    d = q["W"] - Pf(kb) * pscale
    return "ok" if (d < 0 if sgn < 0 else d > 0) else "sign"


if __name__ == "__main__":
    prog = "rt4_high_C.json"
    st = json.load(open(prog)) if os.path.exists(prog) else {}
    if "late" not in st:
        LM.EARLY = False
        st["late"] = kadapt(LM.lower_box, LO, HI, mpf("0.0001"))
        json.dump(st, open(prog, "w"), indent=1)
        print("late", st["late"][0], st["late"][1][:2], flush=True)
    if "escape" not in st:
        st["escape"] = kadapt(EM.check_box, LO, HI, mpf("0.0001"))
        json.dump(st, open(prog, "w"), indent=1)
        print("escape", st["escape"][0], st["escape"][1][:2], flush=True)
    if "C<P" not in st:
        st["C<P"] = kadapt(
            lambda a, b: sign_box(a, b, -1), LO, KS0, mpf("0.0001"), maxd=40
        )
        st["C>P"] = kadapt(
            lambda a, b: sign_box(a, b, 1), KS1, HI, mpf("0.0001"), maxd=40
        )
        json.dump(st, open(prog, "w"), indent=1)
        print(
            "C<P",
            st["C<P"][0],
            st["C<P"][1][:2],
            "C>P",
            st["C>P"][0],
            st["C>P"][1][:2],
            flush=True,
        )
    if "control" not in st:
        # P x (1 + 1e-7) shifts the crossing by ~1e-7 / slope: the upper side must now fail near KS1
        bad = kadapt(
            lambda a, b: sign_box(a, b, 1, arb("1.0000001")),
            KS1,
            KS1 + mpf("1e-5"),
            mpf("1e-6"),
            maxd=12,
        )[1]
        st["control"] = bool(bad)
        json.dump(st, open(prog, "w"), indent=1)
        print("control fails as it must:", st["control"])
