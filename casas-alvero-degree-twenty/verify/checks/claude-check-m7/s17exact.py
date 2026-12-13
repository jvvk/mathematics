"""Exact-pattern test at 17 (Claude, 2026-12-13), used for leaves where every near-zero witness is exactly 0.
Unit witnesses (slots in I minus J) are among the two roots near 1 other than the centroid (the cluster at 1 has three
roots: N17 = (x - 1)^3 mod 17). For every distribution, characteristic 0 with c = 1: f(1) = f(X1) = f(X2) = 0,
saturated by X1 X2 (X1 - 1)(X2 - 1)(X1 - X2) (or the one-root analogue); every ideal must be the unit ideal.
Usage: python3 s17exact.py '<json: name -> [J, I, forced]>' where forced maps slots to 'X1'/'X2' (optional)."""
import json, subprocess, sys
from itertools import product
from math import comb
import sympy as sp
X1, X2, x = sp.symbols("X1 X2 x")
S = lambda e: sp.sstr(sp.expand(e)).replace("**", "^")
def fpoly(J, Y):
    b = {20: sp.Integer(1), 19: sp.Integer(-1)}
    for k in range(18, 6, -1):
        yk = 1 if k in J else Y.get(k, 0)
        b[k] = sp.expand(-sum(comb(20 - k, i - k) * b[i] * yk ** (i - k) for i in range(k + 1, 21)))
    return sp.expand(sum(comb(20, i) * b[i] * x ** i for i in range(7, 21)))
cases = json.loads(sys.argv[1])
for name, (J, I, forced) in cases.items():
    forced = {int(k): v for k, v in forced.items()}
    oc = [k for k in I if k not in J]
    free = [k for k in oc if k not in forced]
    lines = ['LIB "elim.lib";', "ring R = 0, (X1, X2), dp;", "ideal I0, I1;"]
    n = 0
    for vals in product(("X1", "X2"), repeat=len(free)):
        asg = dict(forced); asg.update(zip(free, vals))
        used = sorted(set(asg.values()))
        if not forced and used[0] != "X1":
            continue  # symmetry X1 <-> X2
        Y = {k: {"X1": X1, "X2": X2}[v] for k, v in asg.items()}
        f = fpoly(J, Y)
        eqs = [f.subs(x, 1), f.subs(x, X1)]
        sat = "X1*(X1-1)"
        if "X2" in used:
            eqs.append(f.subs(x, X2)); sat = "X1*X2*(X1-1)*(X2-1)*(X1-X2)"
        else:
            eqs.append(X2)
        tag = "".join(f"{k}:{asg[k]} " for k in sorted(asg))
        lines += [f"I0 = {', '.join(S(e) for e in eqs)};", f"I1 = sat(I0, {sat})[1];",
                  f'print("{name} {tag}-> unit ideal: " + string(I1[1] == 1 && size(std(I1)) == 1));']
        n += 1
    lines.append("quit;")
    open(f"s17exact_{name}.sing", "w").write("\n".join(lines))
    out = subprocess.run(["Singular", "-q", f"s17exact_{name}.sing"], capture_output=True, text=True, timeout=5000)
    res = out.stdout.strip().splitlines()
    bad = [l for l in res if not l.endswith("unit ideal: 1")]
    print(name, "patterns", n, "printed", len(res), "not unit:", bad[:5], out.stderr[-300:], flush=True)
