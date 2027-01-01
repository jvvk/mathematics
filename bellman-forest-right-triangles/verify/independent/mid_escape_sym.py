"""Claude: symbolic identities for the middle.md escape: identity rows (G(u) = 1 for all u on the row, with one
support on an arc) and marks (G(u*) = 1 at u* = 0 and t + pi/2), from mid_kraw's expressions of the construction.
G(u) = s h(pi/2 - t + u) + c h(u - t) + h(pi + u); a support on a point P contributes P.n(alpha + u), on an arc
(C, r) C.n(alpha + u) + r. A row identity means the cos u, sin u coefficients vanish and the constant is 1. An identity
holds by the definitions alone, or modulo the mode's equations with multipliers found and then checked by sympy."""

import sympy as sp

import mid_kraw as MK

k, t, s, c = MK.k, MK.t, MK.s, MK.c
ALPHA = [
    (sp.pi / 2 - t, s),
    (-t, c),
    (sp.pi, sp.Integer(1)),
]  # P, Q, N: direction angle and |n|


def geometry(m):
    Z, eqs, signs, ex = MK.system(m)
    P = {}
    if m <= 4:
        P["T"] = (0, ex["h"])
        arcs = {"M": ((ex["Mx"], ex["My"]), 1)}
        if m <= 2:
            arcs["L"] = ((ex["Lx"], ex["Ly"]), 1)
    elif m == 5:
        P["T"] = (0, ex["h"])
        arcs = {"M": ((ex["Mx"], ex["My"]), 1)}
    else:
        P["T"] = (ex["z"], ex["h"])
        P["Zr"] = (ex["z"], ex["h"])
        P["Zl"] = (-ex["z"], ex["h"])
        arcs = {}
    if m >= 5:
        arcs["A"] = ((-ex["X"] - k * ex["H"], ex["H"] - k * ex["D"]), 1 / c)
    P["E"] = (ex["x"], 0)
    P["E'"] = (-ex["x"], 0)
    P["F"] = (ex["X"], ex["H"])
    P["F'"] = (-ex["X"], ex["H"])
    for nm, (C, r) in list(arcs.items()):
        arcs[nm + "'"] = ((-C[0], C[1]), r)
    return Z, eqs, ex, P, arcs


def value(els, u, P, arcs):
    """G(u) - 1 for the support elements els (names for P, Q, N)."""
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


def is_zero(e):
    """exact: sympy simplification, directly or after k = S/C, sqrt(1 + k^2) = 1/C, C = sqrt(1 - S^2)."""
    if sp.simplify(sp.expand_trig(e)) == 0:
        return True
    C, Sn = sp.symbols('C S', positive=True)
    e = sp.expand_trig(e.subs(sp.sqrt(k**2 + 1), 1 / C).subs(k, Sn / C))
    return sp.simplify(sp.together(e.subs(C, sp.sqrt(1 - Sn**2)))) == 0


def prove_zero(expr, m, Z, eqs, root, kv):
    """expr == 0 at the root: try definitions only, then sum lam_i eq_i with lam_i in a small set times factors of k."""
    import itertools

    subs_root = dict(zip(Z, root))
    subs_root[k] = kv
    val = abs(sp.N(expr.subs(subs_root), 30))
    assert val < 1e-20, ("not zero at the root", val)
    pert = {
        z: v + sp.Float("0.0113") * (i + 1)
        for i, (z, v) in enumerate(subs_root.items())
        if z != k
    }
    pert[k] = kv
    facs = [
        1,
        c,
        1 / c,
        s,
        1 / s,
        k,
        1 / k,
        c**2,
        1 / c**2,
        s * c,
        2,
        sp.Rational(1, 2),
        2 * c,
        2 * s,
        2 * s * c,
    ]
    cands = [0] + [sg * f for f in facs for sg in (1, -1)]
    best = None
    for r_ in range(len(eqs) + 1):
        for idx in itertools.combinations(range(len(eqs)), r_):
            for lams in itertools.product([x for x in cands if x != 0], repeat=r_):
                e2 = expr - sum(
                    (lm * eqs[i] for lm, i in zip(lams, idx)), sp.Integer(0)
                )
                if abs(sp.N(e2.subs(pert), 30)) > 1e-15:
                    continue
                if is_zero(e2):
                    return dict(zip(idx, lams))
        if best is not None:
            break
    return None


def root_point(m, kv):
    MK.HINT.clear()
    z = MK.point(kv, m)
    return [sp.Float(sp.N(str(v), 40), 40) for v in z]


ROWS = {
    0: [("E'", "E", "L'"), ("T", "E'", "M")],
    1: [("E'", "E", "L'"), ("T", "E'", "M")],
    2: [("E'", "E", "L'"), ("T", "E'", "M")],
    3: [("T", "E'", "M")],
    4: [("F'", "E'", "M")],
    5: [("E", "A", "F'"), ("F'", "E'", "M")],
    6: [("E", "A", "F'")],
    7: [("E", "A", "F'")],
}


def mark_elements(m, which):
    """support elements at u = 0 (P at pi/2 - t: E (m = 0) or F; Q at -t: T (left top corner Zl in 7); N at pi: E')
    and at u = t + pi/2 (P at pi: E; Q at pi/2: E; N at 3 pi/2 + t: F' (E' when m = 0))."""
    if which == 0:
        return ("E" if m == 0 else "F", "Zl" if m == 7 else "T", "E'")
    return ("E", "E", "E'" if m == 0 else "F'")


def run(m, kv):
    from mpmath import mpf

    Z, eqs, ex, P, arcs = geometry(m)
    root = root_point(m, mpf(kv))
    kvs = sp.Float(kv, 40)
    out = {}
    for els in ROWS[m]:
        out["row " + ",".join(els)] = [
            prove_zero(e, m, Z, eqs, root, kvs) for e in coeffs(els, P, arcs)
        ]
    for which, u in ((0, sp.Integer(0)), (1, t + sp.pi / 2)):
        if which == 1 and m <= 1:
            continue
        els = mark_elements(m, which)
        out[f"mark {which} " + ",".join(els)] = prove_zero(
            value(els, u, P, arcs), m, Z, eqs, root, kvs
        )
    return out


if __name__ == "__main__":
    import sys

    from mpmath import mp, mpf

    import mid_cons as MC

    for m in [int(x) for x in sys.argv[1:]] or range(8):
        lo, hi = MC.RANGES[m]
        print(m, run(m, mp.nstr((mpf(lo) + mpf(hi)) / 2, 20)))


def angles(m, ex):
    """symbolic boundary angles of the right half (normal diagram), by name."""
    A = dict(d=ex.get('d', MK.d), b=MK.b, a=ex.get('a', MK.a), pi=sp.pi, zero=sp.Integer(0))
    if m <= 4: A['g'] = ex['g']
    if m == 5: A['j'] = MK.j
    if m == 7: A['d'] = 2 * t
    return A


# faces of the right half: (angle name, element left of the boundary, element right of it); an element is a point
# name or an arc name (its point at that angle); the mirrored faces follow by symmetry
FACES = {0: [('d', 'T', 'M'), ('a', 'M', 'L'), ('b', 'L', 'E'), ('pi', 'E', "E'")],
         1: [('d', 'T', 'M'), ('a', 'M', 'L'), ('b', 'L', 'F'), ('g', 'F', 'E'), ('pi', 'E', "E'")],
         2: [('d', 'T', 'M'), ('a', 'M', 'L'), ('b', 'L', 'F'), ('g', 'F', 'E'), ('pi', 'E', "E'")],
         3: [('d', 'T', 'M'), ('b', 'M', 'F'), ('g', 'F', 'E'), ('pi', 'E', "E'")],
         4: [('d', 'T', 'M'), ('b', 'M', 'F'), ('g', 'F', 'E'), ('pi', 'E', "E'")],
         5: [('d', 'T', 'M'), ('j', 'M', 'F'), ('a', 'F', 'A'), ('b', 'A', 'E'), ('pi', 'E', "E'")],
         6: [('d', 'T', 'F'), ('a', 'F', 'A'), ('b', 'A', 'E'), ('pi', 'E', "E'")],
         7: [('zero', 'Zl', 'Zr'), ('d', 'Zr', 'F'), ('a', 'F', 'A'), ('b', 'A', 'E'), ('pi', 'E', "E'")]}


def face_points(m, P, arcs, A, nm, el):
    th = A[nm]
    n = (sp.sin(th), sp.cos(th))
    if el in P: return P[el], n
    C, r = arcs[el]
    return (C[0] + r * n[0], C[1] + r * n[1]), n


def faces(m, kv):
    """each face: the two points have the same support at the boundary normal (exact, modulo the equations)."""
    from mpmath import mpf
    Z, eqs, ex, P, arcs = geometry(m)
    A = angles(m, ex)
    root = root_point(m, mpf(kv))
    out = {}
    for nm, e1, e2 in FACES[m]:
        P1, n = face_points(m, P, arcs, A, nm, e1)
        P2, _ = face_points(m, P, arcs, A, nm, e2)
        expr = (P2[0] - P1[0]) * n[0] + (P2[1] - P1[1]) * n[1]
        out[(nm, e1, e2)] = prove_zero(expr, m, Z, eqs, root, sp.Float(kv, 40))
    return out


ARCS_R = {0: [('M', 'd', 'a'), ('L', 'a', 'b')], 1: [('M', 'd', 'a'), ('L', 'a', 'b')],
          2: [('M', 'd', 'a'), ('L', 'a', 'b')], 3: [('M', 'd', 'b')], 4: [('M', 'd', 'b')],
          5: [('M', 'd', 'j'), ('A', 'a', 'b')], 6: [('A', 'a', 'b')], 7: [('A', 'a', 'b')]}


def seg_length(P, arcs, A, nm, e1, e2):
    """length of the straight piece of the face at normal angle nm: (P2 - P1).e_theta, e_theta = (cos, -sin)."""
    P1, n = face_points(None, P, arcs, A, nm, e1)
    P2, _ = face_points(None, P, arcs, A, nm, e2)
    th = A[nm]
    return (P2[0] - P1[0]) * sp.cos(th) - (P2[1] - P1[1]) * sp.sin(th)


def length_identity(m, kv):
    """2 * (right-half path length) == Esc (scaled boxed E): straight pieces of the faces (top segment Zl-Zr counted
    half per side, bottom excluded) plus r * span of each arc."""
    from mpmath import mpf
    Z, eqs, ex, P, arcs = geometry(m)
    A = angles(m, ex)
    half = sp.Integer(0)
    for nm, e1, e2 in FACES[m]:
        if nm == 'pi': continue
        L_ = seg_length(P, arcs, A, nm, e1, e2)
        half += L_ / 2 if nm == 'zero' else L_
    for arc, lo, hi in ARCS_R[m]:
        half += arcs[arc][1] * (A[hi] - A[lo])
    root = root_point(m, mpf(kv))
    return prove_zero(2 * half - ex['Esc'], m, Z, eqs, root, sp.Float(kv, 40))


def near_identities():
    """the escape value - 1 at each near cut (mid_escape.NEAR) equals the text's deferred switch parameter:
    mode 1, u = t + pi/2, (E, E, F'): e1 = 2cx + nu - 1 (identically);
    mode 3, u = pi - b, (E', E, F'): (M - L).n_b (minus the equation 'one');
    mode 4, u = g + t, (E, F, F'): c[(2X + kH) sin g + k(X + x) cos g] - 1 (identically);
    mode 6, u = pi + d, (F', E', T): (T - M).n_d - 1 with M as in mode 4 (minus sin d times the equation z)."""
    from mpmath import mpf
    t_ = MK.t
    out = {}
    for m, els, kv in ((1, ("E", "E", "F'"), "0.282"), (3, ("E'", "E", "F'"), "0.348"),
                       (4, ("E", "F", "F'"), "0.39"), (6, ("F'", "E'", "T"), "0.41")):
        Z, eqs, ex, P, arcs = geometry(m)
        e = ex
        if m == 1:
            u, par = t_ + sp.pi / 2, MK.compiled(1)["ex"]["e1"]
        elif m == 3:
            u = sp.pi - MK.b
            par = (e["Mx"] - e["Lx"]) * sp.sin(MK.b) + (e["My"] - e["Ly"]) * sp.cos(MK.b)
        elif m == 4:
            u = e["g"] + t_
            par = c * ((2 * e["X"] + k * e["H"]) * sp.sin(e["g"]) + k * (e["X"] + e["x"]) * sp.cos(e["g"])) - 1
        else:
            u = sp.pi + e["d"]
            Kk = c * e["x"] + s * e["H"]
            M = (-c * Kk - s * s * e["X"], s * Kk - s * c * e["X"])
            par = -M[0] * sp.sin(e["d"]) + (e["h"] - M[1]) * sp.cos(e["d"]) - 1
        D = value(els, u, P, arcs) - par
        if m == 6:
            D -= sp.sin(e["d"]) * eqs[1]
        if m == 3:
            D -= eqs[2]
        out[m] = is_zero(D)
        # control: a wrong parameter (scaled by 1.01) must not pass
        out[f"{m} control"] = not is_zero(D - par / 100)
    return out
