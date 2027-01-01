"""Claude: numerical companion of the direct switch identification (direct.md 'Switches'), as mid4_ident_num.py:
50-digit Newton on the augmented outgoing system (Fo, Po) at k*, then every incoming equation and Pn at the mapped
point (direct_switch.mapping); control at the outgoing solution at k* + 1e-6. direct_ident_num.json."""
import json
import sys

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from mpmath import mp, mpf

import direct_kraw as DK
import direct_switch as SW

mp.dps = 50


def run(i):
    o, n = i - 1, i
    Zo, eqo, *_r, exo = DK.system(o)
    Zn, eqn, *_s = DK.system(n)
    mp_ = SW.mapping(i)
    comp = [sp.sympify(e).subs({z: mp_.get(z, z) for z in Zn}, simultaneous=True)
            for e in list(eqn) + [SW.qexpr(n, SW.PN[i])]]
    po = SW.qexpr(o, SW.PO[i])
    X = (DK.k,) + tuple(Zo)
    Fs = [sp.lambdify(X, sp.sympify(e), "mpmath") for e in list(eqo) + [po]]
    k0 = mpf(SW.BR[i]) + mpf("5e-8")
    z0 = DK.point(k0, o)
    sol = mp.findroot(lambda *a: [f(*a) for f in Fs], [k0] + list(z0), tol=mpf(10) ** -45, maxsteps=60)
    vals = {x: sol[j] for j, x in enumerate(X)}
    res = [abs(complex(sp.N(sp.sympify(e).subs(vals), 45))) for e in comp]
    kc = vals[DK.k] + mpf("1e-6")
    Fz = [sp.lambdify(tuple(Zo), sp.sympify(e).subs(DK.k, kc), "mpmath") for e in eqo]
    zc = mp.findroot(lambda *a: [f(*a) for f in Fz], [vals[x] for x in Zo], tol=mpf(10) ** -45, maxsteps=60)
    vc = {DK.k: kc}
    vc.update({x: zc[j] for j, x in enumerate(Zo)})
    ctl = max(abs(complex(sp.N(sp.sympify(e).subs(vc), 30))) for e in comp)
    return {"k*": mp.nstr(vals[DK.k], 30), "in bracket": bool(mpf(SW.BR[i]) < vals[DK.k] < mpf(SW.BR[i]) + mpf("1e-7")),
            "|Po|": float(abs(sp.N(sp.sympify(po).subs(vals), 40))), "max |incoming residual|": max(res),
            "control at k*+1e-6": ctl, "ok": bool(max(res) < 1e-25 and ctl > 1e-12)}


if __name__ == "__main__":
    out = {}
    for i in [int(x) for x in sys.argv[1:]] or range(6):
        out[str(i)] = run(i)
        print(i, out[str(i)], flush=True)
    json.dump(out, open("direct_ident_num.json", "w"), indent=1)
