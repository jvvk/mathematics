"""Check 20 step 1, partition route (Claude 2026-12-13). Pivot 7 at 19, r = 11, D != 0: label tuples (x8, x9, x10)
with x_k H(x_k) = 0, H = h - D z^12 (low7.Hpoly(11)), x10 != 0 (y10 != 0 and H(0) != 0). Split by the equality
pattern of the labels: each slot is 0 (not 10), 1 (= x7), an earlier new value, or a new value v_i. The distinct
nonzero labels {1, v_1, ...} are roots of H iff the successive divided differences H[1], H[1,v1], H[1,v1,v2], ...
vanish (H(1) = 0 holds identically). Distinctness: saturate by the differences and the v_i. Each part gets a
random separating linear form L and a lex basis in shape position; factors of the L polynomial are Galois orbits.
Writes comp20c.json: list of {pattern, poly (coefficients ascending in L, mod 19), x8, x9, x10, w as polynomials in L}."""
import json
import random
import subprocess

import sympy as sp

from low7 import Hpoly, X, z

P = 19
w = sp.Symbol("w")
V = sp.symbols("v1 v2 v3")


def patterns():
    out = []
    for s8 in ("0", "1", "n"):
        for s9 in ("0", "1", "e", "n"):
            for s10 in ("1", "e", "n"):
                out.append((s8, s9, s10))
    return out


def expand_pattern(pat):
    """Map slots to values; 'e' means equal to one of the earlier new values (branch over which)."""
    res = [({}, 0)]
    for k, s in zip((8, 9, 10), pat):
        nxt = []
        for asg, nnew in res:
            if s == "0":
                nxt.append(({**asg, k: sp.Integer(0)}, nnew))
            elif s == "1":
                nxt.append(({**asg, k: sp.Integer(1)}, nnew))
            elif s == "n":
                nxt.append(({**asg, k: V[nnew]}, nnew + 1))
            else:
                for j in range(nnew):
                    nxt.append(({**asg, k: V[j]}, nnew))
        res = nxt
    return res


def divdiff(H, pts):
    col = [sp.expand(H.subs(z, p)) for p in pts]
    out = [col[0]]
    for lev in range(1, len(pts)):
        col = [sp.expand(sp.cancel((col[i + 1] - col[i]) / (pts[i + lev] - pts[i]))) for i in range(len(col) - 1)]
        out.append(col[0])
    return out


rng = random.Random(20261213)
result, total = [], 0
seen = set()
for pat in patterns():
    for asg, nnew in expand_pattern(pat):
        key = tuple(str(asg[k]) for k in (8, 9, 10))
        if key in seen:
            continue
        seen.add(key)
        h, D, a = Hpoly(11, {7: sp.Integer(1), **asg})
        H = sp.expand(h - D * z**12)
        vs = list(V[:nnew])
        dd = divdiff(H, [sp.Integer(1)] + vs)
        assert dd[0] == 0
        eqs = dd[1:] + [sp.expand(w * D - 1)]
        sat = sp.expand(sp.prod(vs) * sp.prod([vs[i] - 1 for i in range(nnew)]) * sp.prod([vs[i] - vs[j] for i in range(nnew) for j in range(i)])) if nnew else sp.Integer(1)
        vars_ = [str(v) for v in vs] + ["w"]
        for attempt in range(15):
            coef = [rng.randrange(1, P) for _ in vars_]
            lform = " + ".join(f"{c}*{v}" for c, v in zip(coef, vars_))
            src = (f"option(redSB); LIB \"elim.lib\"; LIB \"primdec.lib\"; ring R0 = 19,({','.join(vars_)},L),dp; ideal I = "
                   + ",".join(str(e).replace("**", "^") for e in eqs) + f", L - ({lform}); ideal G1 = std(I);"
                   + (f" G1 = std(sat(G1, {str(sat).replace('**', '^')}));" if nnew else "")
                   + " ideal G0 = std(radical(G1)); print(\"VD\"); print(vdim(G1)); print(vdim(G0));"
                   + f" ring R = 19,({','.join(vars_)},L),lp; ideal G = fglm(R0, G0); int n;"
                   + " for(n=1;n<=size(G);n++){print(\"GEN\"); print(G[n]);}"
                   + " list fa = factorize(G[1]); for(n=2;n<=size(fa[1]);n++){print(\"FAC\"); print(fa[1][n]);} quit;")
            out = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=3000).stdout
            vd1, vd = (int(x) for x in out.split("VD")[1].split()[:2])
            if vd == 0:
                break
            gens = [sp.sympify(g.split("FAC")[0].strip().replace("^", "**")) for g in out.split("GEN")[1:]]
            assert gens, out[-2000:]
            Ls = sp.Symbol("L")
            if gens[0].free_symbols == {Ls} and sp.Poly(gens[0], Ls).degree() == vd:
                break
        else:
            raise RuntimeError(f"no separating form for {key}")
        print(f"pattern {key}: vdim {vd1}, radical {vd}", flush=True)
        if vd == 0:
            continue
        total += vd
        para = {}
        for g in gens[1:]:
            s = [t for t in g.free_symbols if t != Ls]
            assert len(s) == 1 and sp.Poly(g, s[0]).degree() == 1 and sp.Poly(g, s[0]).LC() == 1
            para[str(s[0])] = sp.expand(s[0] - g)
        sub = {sp.Symbol(k): v for k, v in para.items()}
        for f in out.split("FAC")[1:]:
            fp = sp.Poly(sp.sympify(f.strip().replace("^", "**")), Ls, modulus=P)
            ex = {}
            for k in (8, 9, 10):
                e = asg[k].subs({v: sub[v] for v in vs}) if nnew else asg[k]
                ex[f"x{k}"] = [int(c) % P for c in sp.Poly(sp.expand(e), Ls, modulus=P).rem(fp).all_coeffs()[::-1]] if sp.expand(e).free_symbols else [int(e) % P]
            ex["w"] = [int(c) % P for c in sp.Poly(sub[w], Ls, modulus=P).rem(fp).all_coeffs()[::-1]]
            result.append(dict(pattern=key, poly=[int(c) % P for c in fp.all_coeffs()[::-1]], **ex))
json.dump(result, open("comp20c.json", "w"))
print("total points", total, "orbits", len(result), "degrees", sorted(len(r["poly"]) - 1 for r in result))
