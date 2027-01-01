"""Claude: RT4 overlap.md sweep over the eight ranges of ov_kraw.RANGES (outside the switch windows and the two
meeting windows). Per k-box: Krawczyk root, pieces and orders (ov_kraw.enclose), 2(p + J + S0) < 2.18 (early-order
target, rt3_orders on [.28, .47]), escape (ov_escape.escape), lower bound with both t late (ov_lower.lower_box).
Adaptive bisection to MINW. Resumable: finished units in ov_sweep.json.
Usage: python3 ov_sweep.py [modes...]; status: python3 ov_sweep.py status"""

import json
import os
import sys
import time

from mpmath import mp, mpf

import ov_escape as OE
import ov_kraw as OK
import ov_lower as OL

mp.dps = 50
OUT = "ov_sweep.json"
UNIT = mpf("2e-4")
MINW = mpf("1e-11")
W0 = mpf("1e-5")


def box_ok(k0, k1, mode, relax=()):
    st, gm, gb = OK.enclose(k0, k1, mode, relax)
    if st != "ok":
        return st
    gm["mode"] = gb["mode"] = mode
    gb["relax"] = gm["relax"] = tuple(relax)
    e = OE.escape(gb, mode)
    if e != "ok":
        return "escape " + e
    lo = OL.lower_box(gm, gb, relax)
    if lo != "ok":
        return "lower " + lo
    return "ok"


W0M = {102: mpf("2e-7"), 202: mpf("2e-7")}  # mode 2: escape gap margins ~1e-5 need narrow boxes


def cover(k0, k1, mode, relax=(), w0=None):
    w0 = w0 or W0M.get(mode, W0)
    n, bad, stack, x = 0, [], [], k0
    while x < k1:
        y = min(x + w0, k1)
        stack.append((x, y))
        x = y
    stack.reverse()
    while stack:
        a, b = stack.pop()
        r = box_ok(a, b, mode, relax)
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
    out = []
    for mode in OK.MODES:
        lo, hi = map(mpf, OK.RANGES[mode])
        x = lo
        while x < hi:
            y = min(x + UNIT, hi)
            out.append((mode, x, y))
            x = y
    return out


def key(mode, a, b):
    return f"{mode}|{mp.nstr(a, 12)}|{mp.nstr(b, 12)}"


if __name__ == "__main__":
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    U = units()
    if sys.argv[1:2] == ["status"]:
        done = [k_ for k_ in (key(*u) for u in U) if k_ in res]
        nb = sum(res[k_][0] for k_ in done)
        nf = sum(len(res[k_][1]) for k_ in done)
        print(
            f"{len(done)}/{len(U)} units, {nb} boxes, {nf} fails",
            [(k_, res[k_][1][:2]) for k_ in done if res[k_][1]][:10],
        )
        sys.exit()
    modes = [int(a) for a in sys.argv[1:]] or list(OK.MODES)
    for mode, a, b in U:
        if mode not in modes:
            continue
        kk = key(mode, a, b)
        if kk in res:
            continue
        t0 = time.time()
        n, bad = cover(a, b, mode)
        res[kk] = (n, bad)
        json.dump(res, open(OUT, "w"), indent=1)
        print(
            kk,
            "boxes",
            n,
            "fails",
            len(bad),
            bad[:2],
            f"{time.time() - t0:.0f}s",
            flush=True,
        )
    print("done")
