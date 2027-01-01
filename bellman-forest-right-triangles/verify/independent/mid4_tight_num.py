"""Claude: middle.md tight family (modes 6-11, both t late), random-point identity test at 60 digits, as
direct_tight_num.py does for direct.md (referee finding 10: mid4_lower_sym only fitted the multipliers, to 1.7e-14).
For each suffix with |S| = 1 at the root (mid4_lower_sym.tight_family) the residual S - e_X is an identity in the
unknowns ('by definitions') or becomes one after adding the integer combination of the mode's equations given by the
fit (rounded; a fit that is not integral to 1e-8 fails). Test: 16 random points of the unknowns' space (perturbations
up to 5e-2 relative and 1e-3 absolute of the root, k moved by up to 2e-3), mpmath at 60 digits, must be below 1e-45;
control: the same expression with the first equation's multiplier changed by one must be above 1e-20 at every point.
Grade: random-point identity test of an analytic expression, not a symbolic proof."""

import json
import random

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from mpmath import mp, mpf

import mid4_cons as MC
import mid4_kraw as MK
import mid4_lower_sym as L

mp.dps = 60
random.seed(20261231)


def lam_f(e):
    syms = sorted(e.free_symbols, key=str)
    return syms, sp.lambdify(syms, e, modules="mpmath")


def run():
    out, allok = {}, True
    for mode in sorted(MC.RANGES):
        lo, hi = map(mpf, MC.RANGES[mode])
        kv = mp.nstr((lo + hi) / 2, 20)
        root = MK.point(mpf(kv), mode)
        Zs = MK.UNK[mode]
        pts = []
        for _ in range(16):
            pt = {zz: mpf(str(v)) * (1 + mpf(random.uniform(-5e-2, 5e-2))) + mpf(random.uniform(-1e-3, 1e-3))
                  for zz, v in zip(Zs, root)}
            pt[MK.k] = mpf(kv) + mpf(random.uniform(-2e-3, 2e-3))
            pts.append(pt)
        for sd, i, tag, names, by_defs, lam, resx, eqs in L.tight_family(mode, kv):
            key = f"{mode} {sd}{i} {tag}"
            if names == "UNNAMED" or (names and names[0] == "UNNAMED"):
                out[key] = ["UNNAMED", False]
                allok = False
                print(key, "UNNAMED", flush=True)
                continue
            for comp, r in enumerate(resx):
                if by_defs:
                    lamc = [0] * len(eqs)
                else:
                    if max(abs(x - round(x)) for x in lam[comp][0]) > 1e-8:
                        out[f"{key} {names[0]} comp{comp}"] = ["nofit", False]
                        allok = False
                        continue
                    lamc = [int(round(x)) for x in lam[comp][0]]
                e = sp.sympify(r) - sum((lc * eq for lc, eq in zip(lamc, eqs)), sp.Integer(0))
                syms, f = lam_f(e)
                worst = max(abs(f(*[pt[x] for x in syms])) for pt in pts)
                s1, f1 = lam_f(e + eqs[0])
                ctl1 = min(abs(f1(*[pt[x] for x in s1])) for pt in pts)
                ok = bool(worst < mpf("1e-45") and ctl1 > mpf("1e-20"))
                allok &= ok
                out[f"{key} {names[0]} comp{comp}"] = [by_defs, lamc, mp.nstr(worst, 3), mp.nstr(ctl1, 3), ok]
                print(key, names[0], comp, by_defs, [x for x in lamc if x], mp.nstr(worst, 3), "control",
                      mp.nstr(ctl1, 3), ok, flush=True)
    out["ALL"] = allok
    json.dump(out, open("mid4_tight_num.json", "w"), indent=1)
    print("ALL", allok)
    raise SystemExit(0 if allok else 1)


if __name__ == "__main__":
    run()
