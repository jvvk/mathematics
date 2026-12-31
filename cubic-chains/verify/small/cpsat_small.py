"""CP-SAT: does a cubic chain exist for n in 295..343? Hamiltonian path via AddCircuit with a dummy node 0.
Writes one JSON line per n to small_results.jsonl (resumable); --fresh solves every n again into
small_results.fresh.jsonl and leaves the recorded file alone. Witness chains are checked
directly. Exits 1 unless every n in 295..343 is conclusive (INFEASIBLE, or a checked chain) and chains exist exactly
for n = 305 and n = 333."""
import json, sys
from pathlib import Path
from ortools.sat.python import cp_model
FRESH = "--fresh" in sys.argv
OUT = Path(__file__).with_name("small_results.fresh.jsonl" if FRESH else "small_results.jsonl")
if FRESH and OUT.exists(): OUT.unlink()
done = {json.loads(l)["n"] for l in OUT.read_text().splitlines()} if OUT.exists() else set()
cubes = {t**3 for t in range(1, 30)}
for n in range(295, 344):
    if n in done: continue
    m = cp_model.CpModel(); arcs = []; lit = {}
    for v in range(1, n + 1):
        lit[(0, v)] = m.NewBoolVar(""); lit[(v, 0)] = m.NewBoolVar("")
        arcs += [(0, v, lit[(0, v)]), (v, 0, lit[(v, 0)])]
    for a in range(1, n + 1):
        for b in range(1, n + 1):
            if a != b and a + b in cubes:
                lit[(a, b)] = m.NewBoolVar(""); arcs.append((a, b, lit[(a, b)]))
    m.AddCircuit(arcs)
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = 600; s.parameters.num_workers = 4
    st = s.Solve(m)
    rec = {"n": n, "status": s.StatusName(st), "time": round(s.WallTime(), 1)}
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        nxt = {a: b for (a, b), x in lit.items() if s.Value(x)}
        chain = []; v = nxt[0]
        while v != 0: chain.append(v); v = nxt[v]
        assert sorted(chain) == list(range(1, n + 1)) and all(chain[i] + chain[i + 1] in cubes for i in range(n - 1))
        rec["chain"] = chain
    with OUT.open("a") as f: f.write(json.dumps(rec) + "\n")
    print(n, rec["status"], rec["time"], flush=True)

lines = [json.loads(l) for l in OUT.read_text().splitlines()]
recs = {r["n"]: r for r in lines}
ok = len(lines) == len(recs) == 49 and sorted(recs) == list(range(295, 344))  # no duplicate or missing n
ok &= all(r["status"] in ("INFEASIBLE", "OPTIMAL", "FEASIBLE") for r in recs.values())
ok &= sorted(n for n, r in recs.items() if r["status"] != "INFEASIBLE") == [305, 333]
for n in (305, 333):
    ch = recs[n].get("chain", [])
    ok &= sorted(ch) == list(range(1, n + 1)) and all(ch[i] + ch[i + 1] in cubes for i in range(n - 1))
print("chains exactly at 305 and 333, all other n in 295..343 infeasible:", ok)
sys.exit(0 if ok else 1)
