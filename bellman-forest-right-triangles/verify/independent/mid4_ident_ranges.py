"""Claude: the side conditions of the mid4 hand identifications (mid4_ident.side_conditions) and the range of every
fold the sigma-fit makes, certified on the outgoing Krawczyk enclosure over the k* bracket. mid4_ident_ranges.json."""
import json

from mpmath import mp, mpf

import mid4_ident as MI

out = {}
for i in (6, 7, 8, 9, 10, 11):
    MI.FOLDS.clear()
    MI.fit(i, mp.nstr(mpf(MI.S.BR[i]) + mpf("5e-8"), 20))
    r = MI.ranges(i, MI.sigma_of(i))
    out[str(i)] = {"items": r, "ok": all(v[0] for v in r.values())}
    print(i, out[str(i)]["ok"], {k_: v for k_, v in r.items() if not k_.startswith("fold")}, len(r), flush=True)
json.dump(out, open("mid4_ident_ranges.json", "w"), indent=1)
