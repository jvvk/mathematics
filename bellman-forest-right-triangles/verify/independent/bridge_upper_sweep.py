"""Claude: sweep of bridge.md modes 20 [.5112915229, .5113345180] and 21 [.5113345190, .51134] (outside the 1e-9
switch windows starting at the bracket ends .5112915219 and .5113345180), per box bridge_upper_cert.box_ok.
Resumable: bridge_upper_sweep.json, one entry per mode."""
import json
import os
import sys
import time

from mpmath import mp, mpf

import bridge_upper_cert as UC

RANGE = {20: (mpf("0.5112915229"), mpf("0.5113345180")), 21: (mpf("0.5113345190"), mpf("0.51134"))}
W0, MINW = mpf("3e-6"), mpf("1e-14")
OUT = "bridge_upper_sweep.json"


def cover(md):
    k0, k1 = RANGE[md]
    n, bad, stack, x = 0, [], [], k0
    while x < k1:
        y = min(x + W0, k1)
        stack.append((x, y))
        x = y
    stack.reverse()
    while stack:
        a, b = stack.pop()
        r = UC.box_ok(a, b, md)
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


if __name__ == "__main__":
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for md in [int(x) for x in sys.argv[1:]] or [21, 20]:
        if str(md) in res:
            print(md, res[str(md)][0], res[str(md)][1][:3])
            continue
        t0 = time.time()
        n, bad = cover(md)
        res[str(md)] = [n, bad]
        json.dump(res, open(OUT, "w"), indent=1)
        print(md, "boxes", n, "fails", len(bad), bad[:3], round(time.time() - t0), "s", flush=True)
