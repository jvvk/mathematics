"""Check 15b, singular branches of lift7 (r = 9, u = 12): re-lift with lift3 (Claude, 2026-12-13).
Progress: sing7_progress.jsonl (one line per leaf)."""
import json, os, sys, time
from lift7 import LEAVES, groups, parse
from lift3 import Eng3, run_branch, extend
PROG = "sing7_progress.jsonl"
rows = [json.loads(l) for l in open("lift7_progress.jsonl")]
todo = [x for x in rows if x["singular"]]
done = {json.loads(l)["idx"] for l in open(PROG)} if os.path.exists(PROG) else set()
only = set(map(int, sys.argv[1].split(","))) if len(sys.argv) > 1 else None
Gs = groups()
for x in todo:
    if x["idx"] in done or (only and x["idx"] not in only): continue
    J, r, u = x["J"], x["r"], x["u"]
    Fl, uu, roots = next(g for g in Gs[r] if str(g[1]) == u)
    eng = Eng3(J, r, Fl, roots)
    one_d = eng.mult.get(eng.F(1), 0) >= 2
    t0 = time.time(); tot = {"dead": 0, "survivors": [], "undecided": [], "solves": 0}
    for a, l in x["singular"]:
        st = run_branch(eng, {int(k): parse(v, eng.F) for k, v in a.items()}, 2 * l, {7}, one_d)
        for k in ("dead", "solves"): tot[k] += st[k]
        tot["survivors"] += st["survivors"]; tot["undecided"] += st["undecided"]
    ext = None
    if any("outside F" in u[-1] for u in tot["undecided"]):
        eng2, emb = extend(eng)
        F = eng.F
        for _ in range(20):
            a_, b_ = F.random_element(), F.random_element()
            assert emb(a_ * b_) == emb(a_) * emb(b_) and emb(a_ + b_) == emb(a_) + emb(b_), "embedding"
        ext = {"dead": 0, "survivors": [], "undecided": [], "solves": 0, "degree": eng2.F.degree()}
        for a, l in x["singular"]:
            st = run_branch(eng2, {int(k): emb(parse(v, eng.F)) for k, v in a.items()}, 2 * l, {7}, one_d)
            for k in ("dead", "solves"): ext[k] += st[k]
            ext["survivors"] += st["survivors"]; ext["undecided"] += st["undecided"]
        print("   extension F_19^%d:" % ext["degree"], "solves", ext["solves"], "dead", ext["dead"], "surv",
              len(ext["survivors"]), "undecided", len(ext["undecided"]), ext["undecided"][:2], flush=True)
    row = dict(idx=x["idx"], extension=ext, J=J, branches=len(x["singular"]), one_double=one_d,
               mults=sorted(str(e) for _, e in roots), **tot)
    with open(PROG, "a") as f: f.write(json.dumps(row, default=str) + "\n")
    print(x["idx"], J, "branches", len(x["singular"]), "solves", tot["solves"], "dead", tot["dead"],
          "surv", len(tot["survivors"]), "undecided", len(tot["undecided"]), tot["undecided"][:2], f"{time.time()-t0:.0f}s", flush=True)
