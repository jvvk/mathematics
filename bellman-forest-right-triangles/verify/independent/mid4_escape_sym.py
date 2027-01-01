"""Claude: sympy proofs for mid4_escape: each identity row has value 1 for every u (its cos u, sin u and constant
coefficients vanish), and each mark value is exactly 1, from mid4_kraw's definitions and, where named, its equations.
Rows and marks use direct_escape_sym's value/coeffs/is_zero (same normals, same symbols)."""

import json
import os
import sys

import sympy as sp

import direct_escape_sym as ES
import mid4_kraw as MK
from mid4_escape import rows_of

t = MK.t


def elements(mode):
    Z, eqs, signs, pos, zero_ok, ex = MK.system(mode)
    y, x = ex["y"], ex["x"]
    P = {
        "T": (0, ex["h"]),
        "E": (x, 0),
        "E'": (-y, 0),
        "K": (ex["Kx"], ex["Ky"]),
        "Y": (ex["Yx"], ex["Yy"]),
        "V": (-ex["Vx"], ex["Vy"]),
    }
    arcs = {"O": ((-y, 0), sp.Integer(1))}
    if mode >= 7:
        P["K0"] = (ex["K0x"], ex["K0y"])
        arcs["U2"] = ((-ex["U2x"], ex["U2y"]), 1 / MK.s)
        arcs["BV"] = ((ex["BVx"], ex["BVy"]), sp.Integer(1))
    if mode <= 8:
        arcs["U"] = ((-ex["Ux"], ex["Uy"]), 1 / MK.s)
    if mode >= 10:
        P["Tr"] = (ex["Trx"], ex["Try"])
    s, c, q = MK.s, MK.c, MK.q
    arcs["L"] = ((-(s * s * y - c * c * x), -q * (x + y)), sp.Integer(1))
    return Z, eqs, ex, P, arcs


def marks(mode):
    """(u, triple, uses-equations): u = 0 P on Y, Q on T, N on the bottom; u = pi + t P on E', Q on the bottom,
    N on T_r; u = pi/2 + t P on the bottom, Q on E, N on V (value 1 by (2): c x + V.n_e = 1)."""
    top = "Tr" if mode >= 10 else "T"
    return [
        (sp.Integer(0), ("Y", "T", "E'")),
        (sp.pi + t, ("E'", "E'", top)),
        (sp.pi / 2 + t, ("E'", "E", "V")),
    ]


def prove(mode):
    Z, eqs, ex, P, arcs = elements(mode)
    res = {}
    for els in rows_of(mode) + ([("E'", "E", "L")] if mode <= 8 else []):
        res[",".join(els)] = [bool(ES.is_zero(e)) for e in ES.coeffs(els, P, arcs)]
    c, e = MK.c, sp.pi / 2 - t
    eq2 = c * ex["x"] + ex["Vx"] * sp.sin(e) + ex["Vy"] * sp.cos(e) - 1  # (2): c x + V.n_e = 1 (local V)
    for u, els in marks(mode):
        v = ES.value(els, u, P, arcs)
        if els == ("E'", "E", "V"):
            v = v - eq2
        res["mark " + ",".join(els)] = bool(ES.is_zero(v))
    return res


def mode7_mark():
    """mode 7 mark u = X + pi, (V, E', K0): value - 1 - (s l2 - u) sin(2 atan u) = s cos(2 atan u) E,
    E = (V - U2).n_F - 1/s, one of mode 7's equations; and the K tie: (K - K0).n_X is another."""
    Z, eqs, ex, P, arcs = elements(7)
    u, uu = ex["X"] + sp.pi, ex["u"]
    tgt = (MK.s * ex["l2"] - uu) * sp.sin(2 * sp.atan(uu))
    E = [q for q in eqs if sp.simplify(q - eqs[2]) == 0][0]
    r0 = ES.value(("V", "E'", "K0"), u, P, arcs) - tgt - MK.s * sp.cos(2 * sp.atan(uu)) * E
    return bool(ES.is_zero(r0))


def mode11_mark():
    """mode 11 mark u = D + pi, (E', E', K0): value - 1 = (v2 - u) cos(I + D - t), by the definitions alone."""
    Z, eqs, ex, P, arcs = elements(11)
    P["K0"] = (ex["K0x"], ex["K0y"])
    r = ES.value(("E'", "E'", "K0"), ex["D"] + sp.pi, P, arcs) - (ex["v2"] - ex["u"]) * sp.cos(
        ex["I"] + ex["D"] - t
    )
    return bool(ES.is_zero(r))


def probe(mode, kv):
    """numerical: each coefficient / mark at the root and at a perturbed point (0 at both => by definitions)."""
    from mpmath import mpf

    Z, eqs, ex, P, arcs = elements(mode)
    root = MK.point(mpf(kv), mode)
    pert = [v + mpf("0.0137") * (i + 1) for i, v in enumerate(root)]
    out = {}
    num = lambda e, vals: float(
        sp.N(e.subs(dict(zip(Z, vals))).subs(MK.k, sp.Float(kv, 40)), 30)
    )
    for els in rows_of(mode) + ([("E'", "E", "L")] if mode <= 8 else []):
        out[",".join(els)] = [
            (num(e, root), num(e, pert)) for e in ES.coeffs(els, P, arcs)
        ]
    for u, els in marks(mode):
        e = ES.value(els, u, P, arcs)
        out["mark " + ",".join(els)] = (num(e, root), num(e, pert))
    return out


if __name__ == "__main__":
    from mpmath import mp, mpf

    import mid4_cons as MC

    if sys.argv[1:2] == ["probe"]:
        for md in range(6, 12):
            lo, hi = map(mpf, MC.RANGES[md])
            for nm, v in probe(md, mp.nstr((lo + hi) / 2, 20)).items():
                print(md, nm, v, flush=True)
        sys.exit()
    OUT = "mid4_escape_sym.json"
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for md in [int(x) for x in sys.argv[1:]] or range(6, 12):
        if str(md) in res:
            continue
        res[str(md)] = prove(md)
        json.dump(res, open(OUT, "w"), indent=1)
        print(md, res[str(md)], flush=True)
