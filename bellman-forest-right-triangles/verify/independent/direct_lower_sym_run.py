"""Claude: prove the tight family symbolically for the modes given (default all); checkpoint per mode in
direct_lower_sym.json (resumable). sympy closes mode -1 only within hours; modes 0..5 are certified by the 60-digit
random-point test direct_tight_num.py (run_all runs this with -1)."""
import json, os, sys, time
from mpmath import mp, mpf
import direct_lower_sym as L
from direct_cons import RANGES
OUT = "direct_lower_sym.json"
res = json.load(open(OUT)) if os.path.exists(OUT) else {}
for md in (tuple(map(int, sys.argv[1:])) or (-1, 0, 1, 2, 3, 4, 5)):
    if str(md) in res:
        continue
    lo, hi = map(mpf, RANGES[md]); kv = mp.nstr((lo + hi) / 2, 20)
    t0 = time.time()
    res[str(md)] = L.prove_tight(md, kv)
    json.dump(res, open(OUT, "w"), indent=1)
    print(md, res[str(md)], round(time.time() - t0), flush=True)
print("all", all(all(r[-1]) for v in res.values() for r in v))
