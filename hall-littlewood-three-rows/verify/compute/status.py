"""Status: which n are done, timings, and headline positivity counts so far."""
import glob
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
files = sorted(glob.glob(os.path.join(HERE, "data", "n*.json")))
print(f"{len(files)} n-files done")
for fn in files:
    d = json.load(open(fn))
    B = d["b_t1_t"]
    neg = sum(1 for r in B for c in r if any(x < 0 for x in c))
    nz = sum(1 for r in B for c in r if any(c))
    print(f"n={d['n']:2d} parts={len(d['partitions']):3d} nonzero b={nz:5d} negative={neg} "
          f"biv={'b_qt' in d} time={d['timing_s']['total']}s")
for u in ["validation.json", "tabulation.json", "formula.json"]:
    p = os.path.join(HERE, u)
    print(f"{u}: {'done' if os.path.exists(p) else 'pending'}")
