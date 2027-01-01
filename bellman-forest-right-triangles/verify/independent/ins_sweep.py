"""Claude: RT4 insert.md sweep over the regular ranges of modes 12-18 (outside the seven 1e-9 switch brackets of the
text's table). Per k-box: Krawczyk root, positive pieces and orders (ins_kraw.enclose), scaled answer < 2.14 (the
early-order target of insert.md on [.456, .512]), escape (ins_escape.escape), lower bound with both t late
(ins_lower.lower_box). Adaptive bisection to MINW. Resumable: finished units in ins_sweep.json, one line per unit.
Usage: python3 ins_sweep.py [mode ...]; status: python3 ins_sweep.py status"""

import json
import os
import sys
import time

from mpmath import mp, mpf

import ins_cons as IC
import ins_escape as IEs
import ins_kraw as IK
import ins_lower as IL

mp.dps = 50
RANGE = {md: tuple(map(mpf, IC.RANGES[md])) for md in range(12, 19)}
RANGE[12] = (mpf("0.456416558"), RANGE[12][1])  # after the switch-12 bracket [.456416557, .456416558]
RANGE[12] = (RANGE[12][0], mpf("0.46859203"))  # up to window 13, which starts 2e-9 below its bracket (ins_switch WLO)
RANGE[18] = (RANGE[18][0], mpf("0.5100242094"))  # up to the bridge switch-19 window (bridge_switch: from .5100242094)
OUT = "ins_sweep.json"
UNIT = mpf("0.001")
MINW = mpf("1e-11")
W0 = {13: mpf("1e-7"), 18: mpf("1e-6")}
TARGET = mpf("2.14")


def box_ok(k0, k1, mode):
    st, gm, gb = IK.enclose(k0, k1, mode)
    if st != "ok":
        return st
    if not (gb["ans"] < TARGET):
        return "ans >= 2.14"
    e = IEs.escape(gb, mode)
    if e != "ok":
        return "escape " + e
    lo = IL.lower_box(mode, gm, gb)
    if lo != "ok":
        return "lower " + lo
    return "ok"


def cover(k0, k1, mode):
    w0 = W0.get(mode, mpf("1e-5"))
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


def units(md):
    lo, hi = RANGE[md]
    out, x = [], lo
    while x < hi:
        y = min(x + UNIT, hi)
        out.append((x, y))
        x = y
    return out


def status():
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for md in sorted(RANGE):
        done = [v for kk, v in res.items() if kk.startswith(f"{md}|")]
        print(
            f"mode {md}: {len(done)}/{len(units(md))} units, {sum(v[0] for v in done)} boxes, "
            f"{sum(len(v[1]) for v in done)} fails {[b for v in done for b in v[1]][:3]}"
        )


def main(modes):
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for md in modes:
        for x, y in units(md):
            key = f"{md}|{mp.nstr(x, 12)}|{mp.nstr(y, 12)}"
            if key in res:
                continue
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
        main([int(a) for a in sys.argv[1:]] or list(range(12, 19)))
