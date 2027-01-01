"""Claude: run direct_escape_sym.prove for every mode, checkpoint per mode in direct_escape_sym.json (resumable)."""
import json, os, time
import direct_escape_sym as S
OUT = "direct_escape_sym.json"
res = json.load(open(OUT)) if os.path.exists(OUT) else {}
for md in (-1, 0, 1, 2, 3, 4, 5):
    if str(md) in res:
        continue
    t0 = time.time()
    res[str(md)] = S.prove(md)
    json.dump(res, open(OUT, "w"), indent=1)
    print(md, res[str(md)], round(time.time() - t0), flush=True)
print("all", all(all(v) if isinstance(v, list) else v for r in res.values() for v in r.values()))
