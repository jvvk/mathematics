"""Claude: direct.md sweep over the regular ranges (outside the six 1e-7 switch windows). Per k-box: Krawczyk root +
branch signs + positive pieces + angle orders + switch-table conditions (direct_kraw.certify_box), escape
(direct_escape.escape), lower bound with both t late (direct_lower.lower_box), and the scaled answer < 2.18 for the
early-t orders (rt3_orders.py certifies W/M > 2.18 on [.28, .47] and > 2.3 below .28). Adaptive bisection to 1e-9.
Resumable: finished units in direct_sweep.json; progress line per unit. Usage: python3 direct_sweep.py [mode ...]"""

import json
import os
import sys
import time

from mpmath import mp, mpf

import direct_escape as DE
import direct_kraw as DK
import direct_lower as DL

mp.dps = 50
BR = ["0.2332126", "0.2477968", "0.2985671", "0.3245519", "0.3422306", "0.3433567"]
W7 = mpf("1e-7")
RANGE = {-1: (mpf("0.23321"), mpf(BR[0])), 5: (mpf(BR[5]) + W7, mpf("0.34695"))}
for i in range(5):
    RANGE[i] = (mpf(BR[i]) + W7, mpf(BR[i + 1]))
OUT = "direct_sweep.json"
UNIT = mpf("0.001")
MINW = mpf("1e-9")


def box_ok(k0, k1, mode):
    st, gm, gb = DK.enclose(k0, k1, mode)
    if st != "ok":
        return st
    if not (gb["ans"] < mpf("2.18")):
        return "ans >= 2.18"
    e = DE.escape(gb, mode)
    if e != "ok":
        return "escape " + e
    lo = DL.lower_box(mode, gm, gb)
    if lo != "ok":
        return "lower " + lo
    return "ok"


def cover(k0, k1, mode, w0=mpf("1e-4")):
    """adaptive cover of [k0, k1]; returns (n boxes, failures)."""
    n, bad = 0, []
    stack = []
    x = k0
    while x < k1:
        y = min(x + w0, k1)
        stack.append((x, y))
        x = y
    stack.reverse()
    while stack:
        a, b = stack.pop()
        r = box_ok(a, b, mode)
        if r == "ok":
            n += 1
        elif b - a > MINW:
            m = (a + b) / 2
            stack += [(m, b), (a, m)]
        else:
            bad.append((mp.nstr(a, 15), mp.nstr(b, 15), r))
    return n, bad


def main(modes):
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for md in modes:
        lo, hi = RANGE[md]
        x = lo
        while x < hi:
            y = min(x + UNIT, hi)
            key = f"{md}|{mp.nstr(x, 12)}|{mp.nstr(y, 12)}"
            if key not in res:
                t0 = time.time()
                n, bad = cover(x, y, md)
                res[key] = [n, bad]
                json.dump(res, open(OUT + ".tmp", "w"), indent=0)
                os.replace(OUT + ".tmp", OUT)
                tot = sum(v[0] for v in res.values())
                nf = sum(len(v[1]) for v in res.values())
                print(
                    f"{key} boxes={n} fails={len(bad)} {round(time.time() - t0)}s | total {tot} boxes {nf} fails",
                    flush=True,
                )
            x = y
    print(
        "done",
        sum(v[0] for v in res.values()),
        "boxes",
        sum(len(v[1]) for v in res.values()),
        "fails",
    )


if __name__ == "__main__":
    main([int(a) for a in sys.argv[1:]] or [-1, 0, 1, 2, 3, 4, 5])
