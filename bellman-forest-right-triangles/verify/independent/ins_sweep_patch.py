"""Claude: re-cover the sweep boxes that failed under the code the main ins_sweep run loaded, with the current code
(the J-in-XC fix in ins_lower). Writes ins_sweep_patch.json; the main run's ins_sweep.json is left to its process."""
import json
import sys

from mpmath import mp, mpf

import ins_sweep as SW

BOXES = [(12, "0.464246570664795", "0.464246570674332")]
out = {}
for md, a, b in BOXES:
    n, bad = SW.cover(mpf(a), mpf(b), md)
    out[f"{md}|{a}|{b}"] = [n, bad]
    print(md, a, b, n, bad, flush=True)
json.dump(out, open("ins_sweep_patch.json", "w"), indent=1)
