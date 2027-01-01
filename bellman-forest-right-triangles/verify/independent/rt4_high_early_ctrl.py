"""Claude: controls for rt4_high_early.py. On the first k-range of each early case (E, B, C, A), the full tree
(polarised corner test and the mean-value fallback both) must pass with the true target and must fail when the
claimed lower bound is raised by 1% (target / .99, applied in both tests). The leaf cache is not read or written.
Writes rt4_high_early_ctrl.json."""
import json

from flint import arb
from mpmath import mpf

import rt4_bern as B
import rt4_high_early as H

H._save_leaves = lambda force=False: None
ORIG_R, ORIG_Q = B.recip_minorant, H.quantities


def run_with(fac, mode):
    H.LEAVES.clear()
    B.recip_minorant = lambda K0, K1, m0: tuple(x * fac for x in ORIG_R(K0, K1, m0))

    def q2(*a, **kw):
        rows, mass, tgt, ms, rest = ORIG_Q(*a, **kw)
        return rows, mass, tgt / fac, ms, rest

    H.quantities = q2
    try:
        lo, hi, f0 = H.ranges(mode)[0]
        F = (H.CUT, H.CUT) if mode == "E" else (f0 * 1000, H.CUT)
        G = (0, H.CUT) if mode == "A" else (H.CUT, H.CUT)
        n, bad, sk = H.rec(mode, (lo * 10**6, hi * 10**6), F, G, H.m0_for(mpf(lo + hi) / 2000))
        return n, len(bad)
    finally:
        B.recip_minorant, H.quantities = ORIG_R, ORIG_Q


if __name__ == "__main__":
    out, ok = {}, True
    for mode in "EBCA":
        n1, b1 = run_with(arb(1), mode)
        n2, b2 = run_with(arb("0.99"), mode)
        out[mode] = {"true target: boxes, fails": [n1, b1], "1% stronger: boxes, fails": [n2, b2]}
        ok = ok and b1 == 0 and n1 > 0 and b2 > 0
        print(mode, out[mode], flush=True)
    out["ALL"] = ok
    json.dump(out, open("rt4_high_early_ctrl.json", "w"), indent=1)
    raise SystemExit(0 if ok else 1)
