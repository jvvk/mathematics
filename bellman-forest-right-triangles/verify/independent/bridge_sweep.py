"""Claude: RT4 bridge.md mode 19 sweep over [.5100242144, .5112915219] (outside the switch-19 window
[.5100242134, .5100242144] and below the switch-20 bracket). Per k-box: Krawczyk root, pieces and orders
(bridge_kraw.enclose), scaled answer < 2.14 (early-order target), escape (bridge_escape.escape), lower bound with
both t late (bridge_lower.lower_box). Adaptive bisection to MINW. Resumable: finished units in bridge_sweep.json.
Usage: python3 bridge_sweep.py [run]; status: python3 bridge_sweep.py status"""

import json
import os
import sys
import time

from mpmath import mp, mpf

import bridge_escape as BE
import bridge_kraw as BK
import bridge_lower as BL

mp.dps = 50
RANGE = (mpf("0.5100242144"), mpf("0.5112915219"))
OUT = "bridge_sweep.json"
UNIT = mpf("1e-4")
MINW = mpf("1e-12")
W0 = mpf("1e-6")
TARGET = mpf("2.14")


def box_ok(k0, k1):
    st, gm, gb = BK.enclose(k0, k1, 19)
    if st != "ok":
        return st
    gm["mode"] = gb["mode"] = 19
    if not (gb["ans"] < TARGET):
        return "ans >= 2.14"
    e = BE.escape(gb, 19)
    if e != "ok":
        return "escape " + e
    lo = BL.lower_box(gm, gb)
    if lo != "ok":
        return "lower " + lo
    return "ok"


def cover(k0, k1):
    n, bad, stack, x = 0, [], [], k0
    while x < k1:
        y = min(x + W0, k1)
        stack.append((x, y))
        x = y
    stack.reverse()
    while stack:
        a, b = stack.pop()
        r = box_ok(a, b)
        if r == "ok":
            n += 1
        elif b - a > MINW:
            m = (a + b) / 2
            stack += [(m, b), (a, m)]
        else:
            bad.append((mp.nstr(a, 15), mp.nstr(b, 15), r))
            if len(bad) > 20:
                break
    return n, bad


def units():
    lo, hi = RANGE
    out, x = [], lo
    while x < hi:
        y = min(x + UNIT, hi)
        out.append((x, y))
        x = y
    return out


def status():
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    print(f"{len(res)}/{len(units())} units, {sum(v[0] for v in res.values())} boxes, "
          f"{sum(len(v[1]) for v in res.values())} fails {[b for v in res.values() for b in v[1]][:3]}")


def main():
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for x, y in units():
        key = f"19|{mp.nstr(x, 12)}|{mp.nstr(y, 12)}"
        if key in res:
            continue
        t0 = time.time()
        n, bad = cover(x, y)
        res[key] = [n, bad]
        json.dump(res, open(OUT + ".tmp", "w"), indent=0)
        os.replace(OUT + ".tmp", OUT)
        print(f"{key} boxes={n} fails={len(bad)} {bad[:2]} {round(time.time() - t0)}s", flush=True)
    status()


if __name__ == "__main__":
    if sys.argv[1:2] == ["status"]:
        status()
    elif sys.argv[1:2] == ["time"]:
        t0 = time.time()
        print(box_ok(mpf("0.5106"), mpf("0.5106") + W0), round(time.time() - t0, 1))
        t0 = time.time()
        print(box_ok(mpf("0.5107"), mpf("0.5107") + W0), round(time.time() - t0, 1))
    else:
        main()
