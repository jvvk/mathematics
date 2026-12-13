"""Check 27, d = t part (Claude, 2026-12-13): index 13, y18 = 1 + e, rows r = 10, 11 (I = {10,12,13,15,16},
{11,12,13,15,16}). Only pivot 7 survives the later-pivot tests (low17_r10.out, low17_r11.out). The pivot-7, D != 0
low points are in shape position over F17 (lex basis x8 > ... > w); each irreducible factor g of the w polynomial
is one Galois orbit, with the low labels polynomials in u = w modulo g. s17gen then runs its lowest-form search and
q-series lifts (displacements ignored below weight 17 - r, as all have valuation >= 1/2) on each orbit.
Usage: python3 s27a.py <r>"""
import subprocess
import sys

import sympy as sp

import s17gen as G17
from low17 import system

r = int(sys.argv[1])
P = 17
u = sp.Symbol("u")
z = sp.Symbol("z")
eqs, vars_, H, D, a = system(r, 7, False)
low_vars = [f"x{i}" for i in range(8, r)]
import random
rng = random.Random(20261213)
for attempt in range(12):  # random linear forms until one separates the points (univariate degree = vdim)
    coef = [rng.randrange(1, 17) for _ in range(len(low_vars) + 1)]
    lform = " + ".join(f"{c}*{v}" for c, v in zip(coef, low_vars + ["w"]))
    src = (f"option(redSB); LIB \"primdec.lib\"; ring R0 = 17,({','.join(low_vars)},w,L),dp; ideal I = "
           + ",".join(str(sp.expand(e)).replace("**", "^") for e in eqs) + f", L - ({lform})"
           + f"; ideal G1 = std(I); ideal G0 = std(radical(G1)); print(\"VDIMS\"); print(vdim(G1)); print(vdim(G0));"
           + f" ring R = 17,({','.join(low_vars)},w,L),lp; ideal G = fglm(R0, G0);"
           + " print(vdim(G)); int n; for(n=1;n<=size(G);n++){print(\"GEN\"); print(G[n]);} "
           "list fa = factorize(G[1]); for(n=2;n<=size(fa[1]);n++){print(\"FAC\"); print(fa[2][n]); print(fa[1][n]);} quit;")
    out = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=3000).stdout
    print("vdim (with multiplicity), vdim of the radical:", out.split("VDIMS")[1].split()[:2], flush=True)
    vd = int(out.split("VDIMS")[1].split()[2])
    gens = [sp.sympify(g.split("FAC")[0].strip().replace("^", "**")) for g in out.split("GEN")[1:]]
    W = sp.Symbol("L")
    uni = gens[0]
    if uni.free_symbols == {W} and sp.Poly(uni, W).degree() == vd:
        print("separating form:", lform, flush=True)
        break
uni = gens[0]
assert uni.free_symbols == {W} and sp.Poly(uni, W).degree() == vd, "not in shape position"
para = {}
for g in gens[1:]:
    syms = [s for s in g.free_symbols if s != W]
    assert len(syms) == 1 and sp.Poly(g, syms[0]).degree() == 1 and sp.Poly(g, syms[0]).LC() == 1, "not shape"
    nm = str(syms[0])
    para[int(nm[1:]) if nm.startswith("x") else nm] = sp.expand(syms[0] - g).subs(W, u)
para = {k: v for k, v in para.items() if isinstance(k, int)}
assert sorted(para) == list(range(8, r)), para
facs = [(int(f.split()[0]), sp.sympify(f.split(None, 1)[1].replace("^", "**")).subs(W, u)) for f in out.split("FAC")[1:]]
assert all(mu == 1 for mu, _ in facs) and sum(sp.Poly(f, u).degree() for _, f in facs) == vd
print(f"r={r}: {vd} points, {len(facs)} orbits, degrees {sorted(sp.Poly(f, u).degree() for _, f in facs)}", flush=True)
X = {i: sp.Symbol(f"x{i}") for i in range(8, r)}
Hp = sp.Poly(H, z)
configs = []
for _, f in facs:
    gpo = sp.Poly(f, u, modulus=P)
    red = {i: sp.Poly(para[i], u, modulus=P).rem(gpo) for i in para}

    def ev(e):
        p = sp.Poly(sp.expand(e), *[X[i] for i in sorted(X)], modulus=P)
        acc = sp.Poly(0, u, modulus=P)
        for mon, c in p.terms():
            t = sp.Poly(int(c), u, modulus=P)
            for i, ex in zip(sorted(X), mon):
                for _ in range(ex):
                    t = (t * red[i]).rem(gpo)
            acc = (acc + t).rem(gpo)
        return acc.as_expr()

    Hu = sum(ev(Hp.coeff_monomial(z**k)) * z**k for k in range(Hp.degree() + 1))
    Du = ev(D)
    low = {7: 1}
    low.update({i: red[i].as_expr() for i in red})
    gc = [int(c) % P for c in gpo.all_coeffs()[::-1]]
    configs.append((low, sp.expand(Hu), Du, f"r={r} pivot 7 orbit deg {gpo.degree()}", gc))
G17.EXTRA_LOW[r] = configs
G17.FORCE_BP0 = True
G17.NODISP_BELOW_1 = r == 11  # r = 11: bbar' != 0 but delta11 enters cubically, e only via e^2 = O(17)
G17.run_set("i13", (12, 13, 15, 16, 17, 18), labJ=(12, 13, 15, 16, 17))
