"""Check 20: find label orbits (x10 != 0, D != 0, p = 19, r = 11, pivot 7) where two slots, or a slot and the pivot
(label 1), share a nonzero label that is a double root of H; Codex's partition by actual witnesses counts each such
orbit once more (Claude 2026-12-13). Orbits from compparts_19_11.jsonl and c20gen.out (msolve parametrization)."""
import json
import flint
import sympy as sp
from low7 import Hpoly, z
P = 19
x8, x9, x10 = sp.symbols("x8 x9 x10")
h, D, a = Hpoly(11, {7: sp.Integer(1), 8: x8, 9: x9, 10: x10})
H = sp.expand(h - D * z**12)
Hc = [sp.Poly(H, z).coeff_monomial(z**k) for k in range(13)]
Hc = [sp.lambdify((x8, x9, x10), c) for c in Hc]


def check(f, xs):
    """f: nmod_poly (orbit), xs: dict slot -> nmod_poly in the root of f. Returns shared double labels."""
    ctx = lambda p: p % f
    X = {k: ctx(xs[k]) for k in xs}
    co = [ctx(flint.nmod_poly([int(c) % P], P)) for c in [0] * 13]
    # evaluate coefficients of H at the labels (polynomials in the orbit root)
    def evc(k):
        expr = sp.Poly(sp.Poly(H, z).coeff_monomial(z**k), x8, x9, x10)
        acc = flint.nmod_poly([0], P)
        for mon, c in expr.terms():
            t = flint.nmod_poly([int(c) % P], P)
            for kk, e in zip((8, 9, 10), mon):
                for _ in range(e):
                    t = (t * X[kk]) % f
            acc = (acc + t) % f
        return acc
    C = [evc(k) for k in range(13)]
    def ev(coeffs, val):
        acc = flint.nmod_poly([0], P)
        for c in reversed(coeffs):
            acc = (acc * val + c) % f
        return acc
    dC = [C[k] * k for k in range(1, 13)]
    out = []
    labels = {7: flint.nmod_poly([1], P), **X}
    for i in labels:
        for j in labels:
            if i < j and ((labels[i] - labels[j]) % f).is_zero() and not labels[i].is_zero():
                if ev(dC, labels[i]).is_zero():
                    out.append((i, j))
    return out


hits = []
for line in open("compparts_19_11.jsonl"):
    rec = json.loads(line)
    if rec["key"][2] == "0":
        continue
    for o in rec["orbits"]:
        f = flint.nmod_poly(o["poly"], P)
        xs = {k: flint.nmod_poly(o[f"x{k}"], P) for k in (8, 9, 10)}
        r = check(f, xs)
        if r:
            hits.append((rec["key"], f.degree(), r, {k: list(map(int, xs[k].coeffs())) for k in xs}))
print("checkpointed patterns: orbits with a shared double label:", hits)
print("(generic pattern v1, v2, v3 has all labels distinct and != 1: no shared label)")
