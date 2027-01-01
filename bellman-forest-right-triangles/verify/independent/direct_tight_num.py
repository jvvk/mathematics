"""Claude: direct.md tight family (TIGHTFILL), random-point identity test at 60 digits.
For each mode and each suffix with |S| = 1 at the root (direct_lower_sym.tight_family), the residual S - e_X is
either an identity in the unknowns (left suffixes, 'by definitions') or the residual plus an integer combination of
the mode's equations is (right suffixes; multipliers fitted, rounded to integers, here all 0 or -1). Test: the
claimed identity at 16 random points of the unknowns' space (perturbations 1e-3 .. 5e-2 of the root, k moved too),
evaluated with mpmath at 60 digits, must be below 1e-45; control: the same expression with the first equation's
multiplier changed by 1 must be nonzero at every point. Grade: random-point identity test of an
analytic expression (a nonzero analytic function vanishes on a measure-zero set), not a symbolic proof."""

import json
import random

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from mpmath import mp, mpf

import direct_kraw as DK
import direct_lower_sym as L
from direct_cons import RANGES

mp.dps = 60
random.seed(20261231)


def lam_f(e):
    syms = sorted(e.free_symbols, key=str)
    return syms, sp.lambdify(syms, e, modules="mpmath")


def run():
    out, allok = {}, True
    for mode in sorted(RANGES):
        lo, hi = map(mpf, RANGES[mode])
        kv = str((lo + hi) / 2)[:14]
        root = DK.point(mpf(kv), mode)
        Zs = DK.UNK[mode]
        rows = L.tight_family(mode, kv)
        pts = []
        for _ in range(16):
            pt = {
                zz: mpf(str(v)) * (1 + mpf(random.uniform(-5e-2, 5e-2)))
                + mpf(random.uniform(-1e-3, 1e-3))
                for zz, v in zip(Zs, root)
            }
            pt[DK.k] = mpf(kv) + mpf(random.uniform(-2e-3, 2e-3))
            pts.append(pt)
        for sd, i, tag, names, by_defs, lam, drop, resx, eqs in rows:
            for comp, r in enumerate(resx):
                lamc = (
                    [0] * len(eqs) if by_defs else [int(round(x)) for x in lam[comp][0]]
                )
                e = r - sum((lc * eq for lc, eq in zip(lamc, eqs)), sp.Integer(0))
                syms, f = lam_f(e)
                vals = [abs(f(*[pt[x] for x in syms])) for pt in pts]
                worst = max(vals)
                # control: the first equation's multiplier off by one
                c1 = e + eqs[0]
                s1, f1 = lam_f(c1)
                ctl1 = min(abs(f1(*[pt[x] for x in s1])) for pt in pts)
                ok = worst < mpf("1e-45") and ctl1 > mpf("1e-20")
                allok &= ok
                out[f"{mode} {sd}{i} {tag} {names[0]} comp{comp}"] = [
                    by_defs,
                    lamc,
                    mp.nstr(worst, 3),
                    mp.nstr(ctl1, 3),
                    ok,
                ]
                print(
                    mode,
                    sd,
                    i,
                    tag,
                    names[0],
                    comp,
                    by_defs,
                    [x for x in lamc if x],
                    mp.nstr(worst, 3),
                    "control",
                    mp.nstr(ctl1, 3),
                    ok,
                    flush=True,
                )
    out["ALL"] = allok
    json.dump(out, open("direct_tight_num.json", "w"), indent=1)
    print("ALL", allok)


if __name__ == "__main__":
    run()
