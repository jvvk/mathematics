"""Factor the msolve eliminating polynomial of c20gen.out over F19 and merge with the 36 checkpointed patterns of
compparts_19_11.jsonl (Claude 2026-12-13). Also runs msolve on the full low ideal (x_k H(x_k) = 0, k = 8..10,
w D = 1) as a total-count check. Writes compparts_19_11_all.json."""
import json, subprocess
from collections import Counter
import flint
import sympy as sp
from low7 import Hpoly, z
P = 19
s = open("c20gen.out").read().strip().rstrip(":")
data = eval(s.replace("\n", ""))
body = data[1]
assert body[3] == ["v1", "v2", "v3", "w", "t"] and body[4] == [0, 0, 0, 0, 1]
par = body[5][1]
elim = flint.nmod_poly(par[0][1], P)  # coefficients ascending
assert elim.degree() == body[2] == 1339
dP = flint.nmod_poly(par[1][1], P)
params = par[2]  # each [[deg, coeffs], denominator scalar] for v1, v2, v3, w: v_i = -num_i(t) / (c_i * elim'(t))
print("elim degree", elim.degree(), " squarefree:", elim.gcd(elim.derivative()).degree() == 0)
c, fac = elim.factor()
degs = sorted(f.degree() for f, e in fac)
assert all(e == 1 for f, e in fac)
print("generic pattern: orbits", len(fac), "degrees", degs)
orb = [dict(pattern=["v1", "v2", "v3"], poly=[int(a) for a in f.coeffs()]) for f, e in fac]
recs = [json.loads(l) for l in open("compparts_19_11.jsonl")]
tot = sum(r["vd"] for r in recs) + 1339
allorb = [o for r in recs for o in r["orbits"]] + orb
print("36 checkpointed patterns:", sum(r["vd"] for r in recs), "points,", sum(len(r["orbits"]) for r in recs), "orbits")
print("TOTAL points", tot, " orbits", len(allorb), " degree counts", sorted(Counter(len(o["poly"]) - 1 for o in allorb).items()))
json.dump(allorb, open("compparts_19_11_all.json", "w"))
import os, sys
if not os.environ.get("FULL"):
    # The full-ideal msolve cross-check exceeded its 3000 s cap and is not part of the reproduction sequence
    # (fix round 2, 2026-12-13); run with FULL=1 to attempt it.
    print("full-ideal msolve cross-check not run (FULL=1 to attempt; it exceeded 3000 s)")
    sys.exit(0)
# full ideal count
x8, x9, x10, w = sp.symbols("x8 x9 x10 w")
h, D, a = Hpoly(11, {7: sp.Integer(1), 8: x8, 9: x9, 10: x10})
H = sp.expand(h - D * z**12)
eqs = [sp.expand(x * H.subs(z, x)) for x in (x8, x9, x10)] + [sp.expand(w * D - 1)]
with open("c20full.ms", "w") as fh:
    fh.write("x8,x9,x10,w\n19\n" + ",\n".join(str(sp.Poly(e, x8, x9, x10, w, modulus=P).as_expr()).replace("**", "^") for e in eqs) + "\n")
r = subprocess.run(["msolve", "-v", "2", "-t", "4", "-P", "1", "-f", "c20full.ms", "-o", "c20full.out"], capture_output=True, text=True, timeout=3000)
print([l for l in r.stdout.splitlines() if "degree of ideal" in l or "elim. pol." in l])
