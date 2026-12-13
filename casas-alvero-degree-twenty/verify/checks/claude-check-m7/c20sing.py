"""Check 20, singular-Jacobian branches of c20lift.py (entries 7, 12, 18, 56): re-lift with lift3 (Claude 2026-12-13;
as sing16.py for Check 16). Series in S = q^(1/2); residue-1 witnesses 'fix' or 'div' when 1 is a double root of H;
witnesses at a double residue tied in all ways to at most two roots. Progress: c20sing_progress.jsonl."""
import json, os, time
from math import lcm
import flint
from engine import Field, P
from lift7 import parse
from lift3 import Eng3, run_branch, extend
import c20chain as C
import c20lift as L
PROG = "c20sing_progress.jsonl"
rows = [json.loads(l) for l in open(L.PROG)]
todo = {}
for x in rows:
    br = [(lf, s) for lf in x["lifts"] for s in lf["singular"]]
    if br:
        todo[tuple(x["key"])] = (x["J"], br)
done = {tuple(json.loads(l)["key"]) for l in open(PROG)} if os.path.exists(PROG) else set()
ents = C.orbits()
el = lambda F, g, cs: sum((F(int(c)) * g ** i for i, c in enumerate(cs)), F(0))
for n in sorted({k[0] for k in todo}):
    o = ents[n]
    f = flint.nmod_poly(o["poly"], P); k0 = f.degree()
    F0 = flint.fq_default_ctx(P, k0) if k0 > 1 else flint.fq_default_ctx(P, 1)
    PR0 = flint.fq_default_poly_ctx(F0)
    g0 = PR0([F0(int(c)) for c in o["poly"]]).roots()[0][0]
    u0, v0, w0 = (el(F0, g0, o[k]) for k in ("x8", "x9", "x10"))
    H0 = [C.evpoly(type("X", (), {"K": F0})(), c, (u0, v0, w0)) for c in C.Hco]
    k1 = lcm(*[g.degree() for g, e in PR0(H0).factor()[1]])
    Fl = Field(k0 * k1); F = Fl.F
    g = flint.fq_default_poly_ctx(F)([F(int(c)) for c in o["poly"]]).roots()[0][0]
    u, v, w = (el(F, g, o[k]) for k in ("x8", "x9", "x10"))
    Hv = [C.evpoly(type("X", (), {"K": F})(), c, (u, v, w)) for c in C.Hco]
    for key in sorted(k for k in todo if k[0] == n):
        if key in done:
            continue
        J, br = todo[key]
        leaves, nodes, rts = L.search(J, F, Hv, {7: F(1), 8: u, 9: v, 10: w})
        eng = Eng3(J, L.r, Fl, rts)
        one_d = eng.mult.get(F(1), 0) >= 2
        t0 = time.time()

        def go(e, conv):
            out = {"dead": 0, "survivors": [], "undecided": [], "solves": 0}
            for lf, (a, l) in br:
                st = run_branch(e, {int(k): conv(parse(v_, F)) for k, v_ in a.items()}, 2 * l, {7}, one_d)
                for k in ("dead", "solves"):
                    out[k] += st[k]
                out["survivors"] += st["survivors"]
                out["undecided"] += st["undecided"]
            return out

        tot = go(eng, lambda x: x)
        ext = None
        if any("outside F" in u_[-1] for u_ in tot["undecided"]):
            eng2, emb = extend(eng)
            ext = go(eng2, emb)
            ext["degree"] = eng2.F.degree()
        row = dict(key=list(key), J=J, branches=len(br), one_double=one_d, **tot, extension=ext)
        with open(PROG, "a") as fh:
            fh.write(json.dumps(row, default=str) + "\n")
        print(key, "branches", len(br), "1 double" if one_d else "", "solves", tot["solves"], "dead", tot["dead"],
              "surv", len(tot["survivors"]), "undecided", len(tot["undecided"]), [u_[-1] for u_ in tot["undecided"][:3]],
              ("ext: dead %d surv %d und %d" % (ext["dead"], len(ext["survivors"]), len(ext["undecided"]))) if ext else "",
              f"{time.time() - t0:.0f}s", flush=True)
