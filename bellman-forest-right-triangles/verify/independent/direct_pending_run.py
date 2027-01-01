"""Claude: resumable chain for the pending direct.md symbolic proofs (switch identification 3-5, corner ids, mode-5 mark).
Results checkpoint in direct_pending.json; each unit skipped once present."""
import json, os, time
from mpmath import mp, mpf
OUT = "direct_pending.json"
res = json.load(open(OUT)) if os.path.exists(OUT) else {}
def unit(key, fn):
    if key in res:
        return
    t0 = time.time()
    res[key] = fn()
    json.dump(res, open(OUT, "w"), indent=1, default=str)
    print(key, res[key], round(time.time() - t0), flush=True)
import direct_escape_sym as ES
unit("corner 4", lambda: ES.corner_ids(4))
unit("corner 5", lambda: ES.corner_ids(5))
unit("mode5 mark", ES.mode5_mark)
import direct_switch as SW
for i in (3, 4, 5):
    unit(f"ident {i}", lambda i=i: SW.identify2(i, mp.nstr(mpf(SW.BR[i]), 12)))
