"""Claude: numerical companion of the mid4 switch identification (middle.md "Switch proof"). For each switch i:
k* to ~1e-35 by bisection on the certified sign of Po (Krawczyk at a point, mp.dps = 50); the outgoing solution
there (midpoints of the Krawczyk enclosure); every incoming equation and Pn evaluated at the mapped point
(mid4_switch.mapping). The hand identification (re-derived in COLDCHECK.md) says all of these vanish at the zero;
here they must be below 1e-25 while the same equations at the unmapped incoming guess are not tested.
Output: mid4_ident_num.json."""
import json
import sys

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from mpmath import mp, mpf

import mid4_ident as MI
import mid4_switch as S

mp.dps = 50


def run(i):
    o, n = i - 1, i
    Mo = S.mod(o)
    b = mpf(S.BR[i])
    k1, k2 = b, b + S.W7
    for _ in range(200):
        m = (k1 + k2) / 2
        v = S.sign_at(i, "o", m)
        if v < 0:
            k1 = m
        elif v > 0:
            k2 = m
        else:
            break
    ks = (k1 + k2) / 2
    kb, kma, K, z0 = Mo.krawczyk(ks, ks, o)
    Zo = tuple(Mo.compiled(o)["Z"])
    vals = {Mo.k: ks}
    vals.update({zz: mpf(Kz.mid()) if hasattr(Kz, "mid") else mpf(str(Kz)) for zz, Kz in zip(Zo, K)})
    _, _, eqo, exo, comp = MI.pieces(i)
    # 50-digit Newton on the augmented square system (outgoing equations, Po) in (k, Zo)
    X = (Mo.k,) + Zo
    Fs = [sp.lambdify(X, sp.sympify(e), "mpmath") for e in list(eqo) + [S.qexpr(i, "o")]]
    x0 = [vals[x] for x in X]
    sol = mp.findroot(lambda *a: [f(*a) for f in Fs], x0, tol=mpf(10) ** -45, maxsteps=50)
    vals = {x: sol[j] for j, x in enumerate(X)}
    ks = vals[Mo.k]
    po = sp.N(sp.sympify(S.qexpr(i, "o")).subs(vals), 40)
    res = [abs(complex(sp.N(sp.sympify(e).subs(vals), 45))) for e in comp]
    # control: the outgoing solution at k* + 1e-6 (not a zero of Po) must leave a residual of that order
    kc = ks + mpf("1e-6")
    Fz = [sp.lambdify(Zo, sp.sympify(e).subs(Mo.k, kc), "mpmath") for e in eqo]
    zc = mp.findroot(lambda *a: [f(*a) for f in Fz], [vals[x] for x in Zo], tol=mpf(10) ** -45, maxsteps=50)
    vc = {Mo.k: kc}
    vc.update({x: zc[j] for j, x in enumerate(Zo)})
    ctl = max(abs(complex(sp.N(sp.sympify(e).subs(vc), 30))) for e in comp)
    return {"control max |residual| at k*+1e-6": ctl, "control ok": bool(ctl > 1e-12), "k*": mp.nstr(ks, 30), "width": mp.nstr(k2 - k1, 3), "|Po|": float(abs(po)),
            "max |incoming residual|": max(res), "n": len(res), "ok": bool(max(res) < 1e-25 and ctl > 1e-12)}


if __name__ == "__main__":
    out = {}
    for i in [int(x) for x in sys.argv[1:]] or [6, 7, 8, 9, 10, 11]:
        out[str(i)] = run(i)
        print(i, out[str(i)], flush=True)
    json.dump(out, open("mid4_ident_num.json", "w"), indent=1)
