"""Check 16, singular branches (components 0 and 4): re-lift with lift3 (Claude, 2026-12-13).
Progress: sing16_progress.jsonl (one line per (component, set))."""
import json, os, sys, time
from math import lcm
import flint
from engine import Field, P
from lift7 import parse
from lift3 import Eng3, run_branch, extend
import check16 as C
PROG = "sing16_progress.jsonl"
rows = [json.loads(l) for l in open("check16_progress.jsonl")]
todo = {}
for x in rows:
    br = [(lf, s) for lf in x["lifts"] for s in lf["singular"]]
    if br: todo[tuple(x["key"])] = (x["J"], br)
done = {tuple(json.loads(l)["key"]) for l in open(PROG)} if os.path.exists(PROG) else set()
comps = C.comps()
for ci in sorted({k[0] for k in todo}):
    vd, gens = comps[ci]
    F0 = flint.fq_default_ctx(P, vd); u0, v0 = C.point(F0, gens)
    Hv0 = [C.ev(F0, c, {C.u_: u0, C.v_: v0}) for c in C.Hc]
    k1 = lcm(*[g.degree() for g, e in flint.fq_default_poly_ctx(F0)(Hv0).factor()[1]])
    Fl = Field(vd * k1); F = Fl.F; u1, v1 = C.point(F, gens)
    Hv = [C.ev(F, c, {C.u_: u1, C.v_: v1}) for c in C.Hc]
    for key in sorted(k for k in todo if k[0] == ci):
        if key in done: continue
        J, br = todo[key]
        leaves, nodes, rts = C.search(J, F, Hv, {7: F(1), 8: u1, 9: v1})
        eng = Eng3(J, C.r, Fl, rts); one_d = eng.mult.get(F(1), 0) >= 2
        t0 = time.time(); tot = {"dead": 0, "survivors": [], "undecided": [], "solves": 0}
        def go(e, conv):
            out = {"dead": 0, "survivors": [], "undecided": [], "solves": 0}
            for lf, (a, l) in br:
                st = run_branch(e, {int(k): conv(parse(v, F)) for k, v in a.items()}, 2 * l, {7}, one_d)
                for k in ("dead", "solves"): out[k] += st[k]
                out["survivors"] += st["survivors"]; out["undecided"] += st["undecided"]
            return out
        tot = go(eng, lambda x: x); ext = None
        if any("outside F" in u[-1] for u in tot["undecided"]):
            eng2, emb = extend(eng); ext = go(eng2, emb); ext["degree"] = eng2.F.degree()
        row = dict(key=list(key), J=J, branches=len(br), one_double=one_d, **tot, extension=ext)
        with open(PROG, "a") as f: f.write(json.dumps(row, default=str) + "\n")
        print(key, J, "branches", len(br), "1 double" if one_d else "", "solves", tot["solves"], "dead", tot["dead"],
              "surv", len(tot["survivors"]), "undecided", len(tot["undecided"]), [u[-1] for u in tot["undecided"][:3]],
              ("ext: dead %d surv %d und %d" % (ext["dead"], len(ext["survivors"]), len(ext["undecided"]))) if ext else "",
              f"{time.time()-t0:.0f}s", flush=True)
