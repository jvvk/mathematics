"""Check 19, index 17: J = {7,9,11,13,14,15,16}, off-J witnesses 8, 10, 12, 17, 18 (Claude, 2026-12-13).
Part A (small): the nonzero free witnesses take at most two values u = y8 and v. 5-adic labels (with the low restriction):
y8, y10, y17 nonzero, y18 different from y8, y10, y17. For every pattern, characteristic 0: g(1) = g(u) = 0 and g(v) = 0
when v occurs; eliminate v by resultants and require a constant gcd in u (Singular)."""
import subprocess
from itertools import product
from math import comb
import sympy as sp
J = (7, 9, 11, 13, 14, 15, 16)
u, v, x = sp.symbols("u v x")
def fpoly(Y):
    b = {20: sp.Integer(1), 19: sp.Integer(-1)}
    for k in range(18, 6, -1):
        yk = 1 if k in J else Y[k]
        b[k] = sp.expand(-sum(comb(20 - k, i - k) * b[i] * yk ** (i - k) for i in range(k + 1, 21)))
    return sp.expand(sp.cancel(sum(comb(20, i) * b[i] * x ** i for i in range(7, 21)) / x ** 7))
pats = []
for y10, y17 in product(("u", "v"), repeat=2):
    for y12 in ("0", "u", "v"):
        for y18 in ("0", "v"):
            if y18 == "v" and "v" in (y10, y17): continue
            pats.append({8: "u", 10: y10, 12: y12, 17: y17, 18: y18})
S = lambda e: sp.sstr(e).replace("**", "^")
lines = ["ring R = 0, (v, u), dp;", "poly g1, gu, gv, r1, r2;"]
for n, p in enumerate(pats):
    Y = {k: {"0": 0, "u": u, "v": v}[s] for k, s in p.items()}
    g = fpoly(Y)
    g1, gu = sp.expand(g.subs(x, 1)), sp.expand(g.subs(x, u))
    tag = "".join(p[k] for k in (8, 10, 12, 17, 18))
    if "v" in p.values():
        gv = sp.expand(g.subs(x, v))
        lines += [f"g1 = {S(g1)};", f"gu = {S(gu)};", f"gv = {S(gv)};",
                  "r1 = resultant(gv, g1, v); r2 = resultant(gv, gu, v);",
                  f'print("{tag} (y8 y10 y12 y17 y18): r1 zero " + string(r1 == 0) + ", r2 zero " + string(r2 == 0) + ", deg_u gcd " + string(deg(gcd(r1, r2))));']
    else:
        lines += [f"g1 = {S(g1)};", f"gu = {S(gu)};",
                  f'print("{tag} (y8 y10 y12 y17 y18): deg_u gcd(g1, gu) " + string(deg(gcd(g1, gu))));']
lines.append("quit;")
open("s19small.sing", "w").write("\n".join(lines))
out = subprocess.run(["true"]) if 0 else subprocess.run(["Singular", "-q", "s19small.sing"], capture_output=True, text=True, timeout=3000)
print("Part A:", len(pats), "patterns"); print(out.stdout.strip()); print(out.stderr.strip()[-400:])

# Part B1a: at least three distinct nonzero values, s < 1/10 and Bx != 0, hence s = 1/11. q = y8 (label 1, exact pivot).
# The root equation numerator starts at q^8 (B7 = 0 mod 19, B8 = 0 mod 19, b9 a unit), so Eng3(J, r = 8) divides by q^8,
# and 19 = unit * q^11 gives precision N = 11 = 19 - 8. Labels: 0 (exact zero, since all 12 near-zero roots have
# valuation s) or twelfth roots of unity; reduced root form 14 (Bx) z^7 (1 - z^12), simple at every label.
import json
from engine import Field
from lift3 import Eng3, run_branch
import lift7
Fl = Field(2); F = Fl.F
mu12 = [(r_, e) for r_, e in Fl.poly([1] + [0] * 11 + [-1]).roots()]
assert len(mu12) == 12 and all(e == 1 for _, e in mu12)
eng = Eng3(J, 8, Fl, mu12)
assert eng.N == 11
D = json.load(open("sieve7.json"))
eng.labs = [(c0, tuple(s_)) for c0, s_ in D["labels"] if all(s_[i - 7] == c0 for i in J) and s_[1] != 0]
print("Part B1a: labels", len(eng.labs), "off", eng.off, "gaps", eng.gap)
Bv = {8: 10, 10: 14, 12: 4, 18: 10}
def accept(a):
    if not all(k in a for k in (10, 12, 18)): return True
    bx = sum((F(c) * a[k] for k, c in Bv.items()), F(0))
    nz = {a[k] for k in a if a[k] != 0}
    return bx != 0
st = run_branch(eng, {8: F(1)}, 2, {8}, False, accept)
print("Part B1a: solves", st["solves"], "dead", st["dead"], "survivors", len(st["survivors"]), "undecided", len(st["undecided"]), st["undecided"][:3])

# Part B1b: s < 1/10, Bx = 0 (then 1/11 < s < 1/10, lambda = q^2/b7 with 0 < v(lambda) = 1 - 10 s < s).
# Tuples (x8 = 1, x10, x12, x18) over mu12 u {0} with Bx = 0, Lx = 0, y10 != 0, y18 != y8, y10 (5-adic labels).
# First correction of a label zeta: eps = (h(zeta) - h(1)) / (168 zeta^11), h = 144 z + 60 z^2; need L.eps = 0.
Lv = {8: 18, 10: 11, 12: 7, 18: 2}
dom = [F(0)] + [r_ for r_, _ in mu12]
hh = lambda w: F(144) * w + F(60) * w ** 2
tuples = []
for x10, x12, x18 in product(dom, repeat=3):
    xs = {8: F(1), 10: x10, 12: x12, 18: x18}
    if x10 == 0 or x18 == xs[8] or x18 == x10: continue
    if sum((F(c) * xs[k] for k, c in Bv.items()), F(0)) != 0: continue
    if sum((F(c) * xs[k] for k, c in Lv.items()), F(0)) != 0: continue
    eps = {k: ((hh(w) - hh(F(1))) / (F(168) * w ** 11) if w != 0 else F(0)) for k, w in xs.items()}
    tuples.append(({k: str(w) for k, w in xs.items()}, str(sum((F(c) * eps[k] for k, c in Lv.items()), F(0)))))
print("Part B1b: tuples with Bx = Lx = 0:", tuples)
