"""Check 27, r = 11 later pivots and D = 0 (Claude 2026-12-13). Index 13 row I = {11,12,13,15,16}, J' = J + {18}.
Low points from low17.system (pivot j: x_i = 0 below j are inner witnesses, residue 0 at scale q = y_j, d = t = 1/6).
E's linear and quadratic parts (displacement at 11 omitted: it enters cubically, valuation 3/2). Inner witnesses
have zero linear coefficients mod 17, so up to valuation 2d = 1/3 only residues matter, given exact merges at
equal simple nonzero labels. For each point: x14 ranges over 0 and the roots of H; the linear form must vanish;
then the quadratic form (residues, merged) must vanish."""
import subprocess
from math import comb

import flint
import sympy as sp

import s17gen as G17
from low17 import system

P = 17
z = sp.Symbol("z")
Jp = (12, 13, 15, 16, 17, 18)
I = [11, 12, 13, 15, 16]
V, wt, E = G17.Epoly(Jp, I, lambda k: 99 if k in I else 2, 4)
pos = {k: n for n, k in enumerate(V)}
lin = {k: E.get(tuple(1 if t == pos[k] else 0 for t in range(len(V))), 0) % P for k in V}
quad = {mm: c % P for mm, c in E.items() if sum(mm) == 2 and mm[pos[11]] == 0 and c % P}
print("V", V, "linear mod 17:", lin)
print("quadratic (no slot 11) mod 17:", {tuple(V[j] for j in range(len(V)) for _ in range(mm[j])): c for mm, c in quad.items()})


def points(j, Dzero):
    eqs, vars_, H, D, a = system(11, j, Dzero)
    src = (f"option(redSB); ring R0 = 17,({','.join(vars_)}),dp; ideal I = " + ",".join(str(sp.expand(e)).replace("**", "^") for e in eqs)
           + f"; ideal G0 = std(I); print(vdim(G0)); ring R = 17,({','.join(vars_)}),lp; ideal G = fglm(R0, G0); int n;"
           + " for(n=1;n<=size(G);n++){print(\"GEN\"); print(G[n]);} quit;")
    out = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=600).stdout
    gens = [sp.sympify(g.strip().replace("^", "**")) for g in out.split("GEN")[1:]]
    return gens, vars_, H, D, a


for j, Dzero in ((8, False), (9, False), (10, False), (7, True)):
    gens, vars_, H, D, a = points(j, Dzero)
    syms = [sp.Symbol(v) for v in vars_]
    last = syms[-1]
    uni = [g for g in gens if g.free_symbols == {last}][0]
    deg = sp.Poly(uni, last).degree()
    N = deg
    while True:  # a field containing the orbit and splitting H at each point
        F = flint.fq_default_ctx(P, N)
        PR = flint.fq_default_poly_ctx(F)
        ok = True
        pts = []
        for rt, _ in PR([F(int(c) % P) for c in sp.Poly(uni, last).all_coeffs()[::-1]]).roots():
            val = {last: rt}
            for s in reversed(syms[:-1]):
                g = [g for g in gens if s in g.free_symbols and sp.Poly(g, s).degree() == 1][0]
                rest = sp.expand(s - g)  # s = rest(later vars)
                pr = sp.Poly(rest, *[t for t in syms if t in val], modulus=P) if rest.free_symbols else None
                v = F(int(rest) % P) if pr is None else sum((F(int(c) % P) * eval_mon(val, mon, pr.gens) for mon, c in pr.terms()), F(0)) if False else None
                if pr is not None:
                    v = F(0)
                    for mon, c in pr.terms():
                        t = F(int(c) % P)
                        for gsym, e in zip(pr.gens, mon):
                            t *= val[gsym] ** e
                        v += t
                val[s] = v
            Hs = sp.Poly(H, z)
            def evx(e):
                e = sp.expand(e)
                if not e.free_symbols:
                    return F(int(e) % P)
                pe = sp.Poly(e, *[sp.Symbol(f"x{i}") for i in range(j + 1, 11)], modulus=P)
                tot = F(0)
                for mon, c in pe.terms():
                    t = F(int(c) % P)
                    for gsym, ex in zip(pe.gens, mon):
                        t *= val[gsym] ** ex
                    tot += t
                return tot
            Hp = PR([evx(Hs.coeff_monomial(z**i)) for i in range(Hs.degree() + 1)])
            hr = Hp.roots()
            if sum(e for _, e in hr) < Hp.degree():
                ok = False
                break
            lab = {k: (F(0) if k < j else F(1) if k == j else val[sp.Symbol(f"x{k}")]) for k in range(7, 11)}
            # a_j at THIS point (fix round 2: it was evaluated after the loop, at the last point only)
            aj = evx(a[j]) if 7 < j < 11 else None
            pts.append((lab, Hp, hr, aj))
        if ok:
            break
        N += deg
    print(f"\npivot {j} {'D=0' if Dzero else 'D!=0'}: {len(pts)} points over F_17^{N}", flush=True)
    for lab, Hp, hr, aj in pts:
        mult = {x: e for x, e in hr}
        note = []
        if j < 11 and j > 7:
            note.append(f"a_{j} = {aj}")
        if Dzero:
            note.append(f"H(0) = {Hp(F(0))}")
        for x14 in [F(0)] + [x for x, _ in hr]:
            L = sum((F(lin[k]) * lab[k] for k in range(7, 11)), F(0)) + F(lin[14]) * x14
            if L != 0:
                continue
            labs = dict(lab); labs[14] = x14
            Q = F(0)
            for mm, c in quad.items():
                t = F(c)
                for jj, e in enumerate(mm):
                    if e:
                        t *= labs[V[jj]] ** e
                Q += t
            simple = x14 != 0 and mult.get(x14, 0) == 1
            print("   labels", {k: str(v) for k, v in labs.items()}, "L = 0; x14 = x10:", x14 == lab[10],
                  "simple:", simple, "mult(x10):", mult.get(lab[10], 0), "Q =", Q, "|", "; ".join(note), flush=True)
