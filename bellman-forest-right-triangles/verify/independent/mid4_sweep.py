"""Claude: RT4 middle.md sweep over the regular ranges (outside the six 1e-7 switch windows at the table's starts),
plus mode 5 of direct.md continued from .34695 to .3469502 (direct_sweep's box test). Per k-box: Krawczyk root,
branch signs, positive pieces, angle orders and the lower-bound side conditions (mid4_kraw.certify_box), escape
(mid4_escape.escape), lower bound with both t late (mid4_lower.lower_box), and the scaled answer < 2.18 for the
early-t orders (overlap.md's four tests, certified on [.28, .47] by rt3_orders.py). Adaptive bisection to 1e-9.
Resumable: finished units in mid4_sweep.json; one progress line per unit. Usage: python3 mid4_sweep.py [mode ...]
(mode 5 = the direct.md extension); status: python3 mid4_sweep.py status"""

import json
import os
import sys
import time

from mpmath import mp, mpf

import direct_sweep as DS
import mid4_escape as ME
import mid4_kraw as MK
import mid4_lower as ML

mp.dps = 50
BR = ["0.3469502", "0.3567654", "0.3653307", "0.4195069", "0.4250244", "0.4439978"]
W7 = mpf("1e-7")
RANGE = {5: (mpf("0.34695"), mpf(BR[0])), 11: (mpf(BR[5]) + W7, mpf("0.456416553"))}  # mode 11 ends at the switch-12 window (ins_switch)
for i in range(5):
    RANGE[6 + i] = (mpf(BR[i]) + W7, mpf(BR[i + 1]))
OUT = "mid4_sweep.json"
UNIT = mpf("0.001")
MINW = mpf("1e-9")


def box_ok(k0, k1, mode):
    if mode == 5:
        return DS.box_ok(k0, k1, 5)
    st, gm, gb = MK.enclose(k0, k1, mode)
    if st != "ok":
        return st
    if not (gb["ans"] < mpf("2.18")):
        return "ans >= 2.18"
    e = ME.escape(gb, mode)
    if e != "ok":
        return "escape " + e
    lo = ML.lower_box(mode, gm, gb)
    if lo != "ok":
        return "lower " + lo
    return "ok"


def cover(k0, k1, mode, w0=mpf("3e-5")):
    n, bad, stack, x = 0, [], [], k0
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


def status():
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for md in sorted(RANGE):
        lo, hi = RANGE[md]
        units = int(((hi - lo) / UNIT) + 1 - 1e-12) if hi > lo else 0
        done = [v for kk, v in res.items() if kk.startswith(f"{md}|")]
        print(
            f"mode {md}: {len(done)}/{max(units, 1)} units, {sum(v[0] for v in done)} boxes, "
            f"{sum(len(v[1]) for v in done)} fails {[b for v in done for b in v[1]][:3]}"
        )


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
                    f"{key} boxes={n} fails={len(bad)} {bad[:2]} {round(time.time() - t0)}s | total {tot} boxes {nf} fails",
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
    if sys.argv[1:2] == ["status"]:
        status()
    else:
        main([int(a) for a in sys.argv[1:]] or [5, 6, 7, 8, 9, 10, 11])
