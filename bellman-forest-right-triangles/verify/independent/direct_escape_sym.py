"""Claude: symbolic identity rows and marks for the direct.md escape (own code, sympy, from direct_kraw.system).
G(u) = s h(pi/2 - t + u) + c h(u - t) + h(pi + u) in global scaled coordinates (left half mirrored). A row is a triple
of elements (P, Q, N supports) with one arc point moving; the identity G(u) = 1 for all u means the cos u, sin u
coefficients vanish and the constant is 1. Each is proved by the definitions alone (sympy simplification, after the
substitution k = S/C), or modulo the mode's equations with explicit multipliers checked by sympy."""

import sys

import sympy as sp

import direct_kraw as DK

k, t, s, c = DK.k, DK.t, DK.s, DK.c
ALPHA = [(sp.pi / 2 - t, s), (-t, c), (sp.pi, sp.Integer(1))]


def elements(mode):
    Z, eqs, signs, pos, zero_ok, ex = DK.system(mode)
    P = {
        "T": (0, ex["h"]),
        "E": (ex["x"], 0),
        "E'": (-ex["y"], 0),
        "K": (ex["Kx"], ex["Ky"]),
        "Y": (ex["Yx"], ex["Yy"]),
        "V": (-ex["Vx"], ex["Vy"]),
    }
    arcs = {
        "M": ((ex["Mx"], ex["My"]), sp.Integer(1)),
        "Q": ((ex["Qx"], ex["Qy"]), 1 / c),
        "L": ((-ex["Lx"], ex["Ly"]), sp.Integer(1)),
        "U": ((-ex["Ux"], ex["Uy"]), 1 / s),
    }
    return Z, eqs, ex, P, arcs


def value(els, u, P, arcs):
    out = -sp.Integer(1)
    for (al, w), nm in zip(ALPHA, els):
        n = (sp.sin(al + u), sp.cos(al + u))
        if nm in P:
            out += w * (P[nm][0] * n[0] + P[nm][1] * n[1])
        else:
            C, r = arcs[nm]
            out += w * (C[0] * n[0] + C[1] * n[1] + r)
    return out


def coeffs(els, P, arcs):
    u = sp.Symbol("u")
    f = sp.expand(sp.expand_trig(value(els, u, P, arcs)))
    A = f.coeff(sp.cos(u))
    B = f.coeff(sp.sin(u))
    C0 = sp.expand(f - A * sp.cos(u) - B * sp.sin(u))
    return [A, B, C0]


def numeric(e, Z, vals, kv):
    sub = dict(zip(Z, vals))
    sub[k] = kv
    return sp.N(e.subs(sub), 40)


ROWS = {
    -1: [("E", "Q", "E'"), ("E'", "E", "L"), ("T", "E'", "M")],
    0: [("E", "Q", "E'"), ("E'", "E", "L"), ("U", "E'", "K"), ("T", "E'", "M")],
    1: [("E'", "E", "L"), ("U", "E'", "K"), ("T", "E'", "M")],
    2: [("E'", "E", "L"), ("U", "E'", "K"), ("T", "E'", "M")],
    3: [("E'", "E", "L"), ("U", "E'", "K"), ("T", "E'", "M")],
    4: [("E'", "E", "L"), ("U", "E'", "K")],
    5: [("U", "E'", "K")],
}


def mark_triples(mode):
    """exact marks: u = 0 (P on Y/E, Q on T, N on bottom), u = pi + t (P on E', Q on E', N on T: left endpoint, bottom,
    T), u = pi/2 + t from mode 2 (P on E', Q on E, N on V)."""
    Pm = "Y" if mode >= 3 else "E"
    out = [(sp.Integer(0), (Pm, "T", "E'")), (sp.pi + t, ("E'", "E'", "T"))]
    if mode >= 2:
        out.append((sp.pi / 2 + t, ("E'", "E", "V")))
    return out


def probe(mode, kv="0.3"):
    """numerical classification: each coefficient at the root (must be 0) and at a perturbed point (0 => by defs)."""
    from mpmath import mpf

    Z, eqs, ex, P, arcs = elements(mode)
    root = DK.point(mpf(kv), mode)
    pert = [v + mpf("0.0137") * (i + 1) for i, v in enumerate(root)]
    out = {}
    for els in ROWS[mode]:
        cf = coeffs(els, P, arcs)
        out[",".join(els)] = [
            (
                float(numeric(e, Z, root, sp.Float(kv, 40))),
                float(numeric(e, Z, pert, sp.Float(kv, 40))),
            )
            for e in cf
        ]
    for u, els in mark_triples(mode):
        e = value(els, u, P, arcs)
        out["mark " + ",".join(els)] = (
            float(numeric(e, Z, root, sp.Float(kv, 40))),
            float(numeric(e, Z, pert, sp.Float(kv, 40))),
        )
    return out


if __name__ == "__main__":
    from mpmath import mp, mpf

    from direct_cons import RANGES

    for md in [int(x) for x in sys.argv[1:]] or range(-1, 6):
        lo, hi = map(mpf, RANGES[md])
        kv = mp.nstr((lo + hi) / 2, 20)
        for nm, v in probe(md, kv).items():
            print(md, nm, v, flush=True)


def fast_zero(e):
    """exact sufficient test: after expand_trig, the rational half-angle substitution sin x = 2w/(1 + w^2),
    cos x = (1 - w^2)/(1 + w^2) for every symbol x; True only if the numerator expands to 0 (False: undecided)."""
    e = sp.expand(sp.expand_trig(sp.sympify(e)))
    if e == 0:
        return True
    rep = {}
    for x_ in sorted(e.free_symbols, key=str):
        w = sp.Symbol("w_" + str(x_))
        rep[sp.sin(x_)] = 2 * w / (1 + w**2)
        rep[sp.cos(x_)] = (1 - w**2) / (1 + w**2)
    e2 = e.xreplace(rep)
    from sympy.functions.elementary.trigonometric import InverseTrigonometricFunction, TrigonometricFunction

    if any(isinstance(a, (TrigonometricFunction, InverseTrigonometricFunction)) for a in sp.preorder_traversal(e2)):
        return False
    num_, _ = sp.fraction(sp.together(e2))
    return sp.expand(num_) == 0


def is_zero(e):
    """exact: the fast half-angle test, else sympy simplification after k = S/C, sqrt(1 + k^2) = 1/C,
    C = sqrt(1 - S^2) (S = sin t)."""
    if fast_zero(e):
        return True
    e = sp.expand_trig(e)
    if sp.simplify(e) == 0:
        return True
    Cc, Sn = sp.symbols("C_ S_", positive=True)
    e2 = sp.expand_trig(e.subs(sp.sqrt(k**2 + 1), 1 / Cc).subs(k, Sn / Cc))
    e2 = e2.subs(sp.atan(Sn / Cc), sp.asin(Sn))
    e2 = sp.expand_trig(e2).subs(Cc, sp.sqrt(1 - Sn**2))
    return sp.simplify(sp.together(sp.expand(e2))) == 0


def prove(mode):
    Z, eqs, ex, P, arcs = elements(mode)
    res = {}
    for els in ROWS[mode]:
        res[",".join(els)] = [is_zero(e) for e in coeffs(els, P, arcs)]
    for u, els in mark_triples(mode):
        res["mark " + ",".join(els)] = is_zero(value(els, u, P, arcs))
    return res


def mark_ge(mode):
    """modes < 2: value of (E', E, V) at u = pi/2 + t minus (1/w - 1) is identically 0 (so the value is 1/w >= 1)."""
    Z, eqs, ex, P, arcs = elements(mode)
    w = sp.sqrt(1 - DK.z**2)
    return is_zero(value(("E'", "E", "V"), sp.pi / 2 + t, P, arcs) - (1 / w - 1))


def corner_ids(mode):
    """modes 4, 5: (K - M).n_b - 1 == 0 and (K - M).n_C - 1 - sin(delta)(m - u) == 0, delta = 2 atan u."""
    Z, eqs, ex, P, arcs = elements(mode)
    KM = (ex["Kx"] - ex["Mx"], ex["Ky"] - ex["My"])
    nb = (sp.sin(ex["b"]), sp.cos(ex["b"]))
    nC = (sp.sin(ex["C"]), sp.cos(ex["C"]))
    dl = 2 * sp.atan(ex["u"])
    return (is_zero(KM[0] * nb[0] + KM[1] * nb[1] - 1),
            is_zero(KM[0] * nC[0] + KM[1] * nC[1] - 1 - sp.sin(dl) * (ex["m"] - ex["u"])))


def mode5_mark():
    """mode 5: value of (E', E, V) at u = pi - A, minus 1, equals z (d w (1 + w) - z)/(1 + w), w = sqrt(1 - z^2)."""
    Z, eqs, ex, P, arcs = elements(5)
    w = sp.sqrt(1 - DK.z**2)
    rhs = DK.z * (ex["d"] * w * (1 + w) - DK.z) / (1 + w)
    return is_zero(value(("E'", "E", "V"), sp.pi - ex["A"], P, arcs) - rhs)


def corner_ids_struct():
    """modes 4, 5, from the definitions alone (direct_kraw.system: K = M + n_b + m e_b, C = b + delta,
    delta = 2 atan u), with M, b, m, u generic symbols:
      (K - M).n_b - 1 = 0,  (K - M).n_C - 1 - sin(delta)(m - u) = 0,
      and Delta(phi) = (K - M).n_phi - 1 = cos(phi - b) + m sin(phi - b) - 1 for every phi."""
    Mx, My, b, m, u, ph = sp.symbols("Mx My b m u phi", real=True)
    nv = lambda v: (sp.sin(v), sp.cos(v))
    ev = lambda v: (sp.cos(v), -sp.sin(v))  # d/dv n_v
    K = (Mx + nv(b)[0] + m * ev(b)[0], My + nv(b)[1] + m * ev(b)[1])
    KM = (K[0] - Mx, K[1] - My)
    dot = lambda p, r: p[0] * r[0] + p[1] * r[1]
    dl = 2 * sp.atan(u)
    C = b + dl
    r1 = sp.simplify(dot(KM, nv(b)) - 1) == 0
    r2 = sp.simplify(sp.expand_trig(dot(KM, nv(C)) - 1 - sp.sin(dl) * (m - u))) == 0
    r3 = sp.simplify(sp.expand_trig(dot(KM, nv(ph)) - (sp.cos(ph - b) + m * sp.sin(ph - b)))) == 0
    return [r1, r2, r3]


def mode5_mark_struct():
    """mode5_mark from the definitions alone, in generic symbols t, th = asin z, y, d (mode 5: d = dd free,
    A = B = e - th by the equation A = B, F = 2e - B = e + th, x + y = (1 - d z)/c, V = (y, 0) - d e_F local,
    global points E' = (-y, 0), E = (x, 0), V = (-Vx, Vy)): value of (E', E, V) at u = pi - A, minus 1,
    equals z (d w (1 + w) - z)/(1 + w), z = sin th, w = cos th."""
    t, th, y, d = sp.symbols("t theta y d", real=True)
    s_, c_ = sp.sin(t), sp.cos(t)
    z, w = sp.sin(th), sp.cos(th)
    e = sp.pi / 2 - t
    A, F = e - th, e + th
    x = (1 - d * z) / c_ - y
    Vl = (y - d * sp.cos(F), d * sp.sin(F))
    P = {"E'": (-y, 0), "E": (x, 0), "V": (-Vl[0], Vl[1])}
    alpha = [(sp.pi / 2 - t, s_), (-t, c_), (sp.pi, sp.Integer(1))]
    u = sp.pi - A
    val = -sp.Integer(1)
    for (al, wt), nm in zip(alpha, ("E'", "E", "V")):
        val += wt * (P[nm][0] * sp.sin(al + u) + P[nm][1] * sp.cos(al + u))
    rhs = z * (d * w * (1 + w) - z) / (1 + w)
    return sp.simplify(sp.expand_trig(sp.simplify((val - rhs) * (1 + w)))) == 0
