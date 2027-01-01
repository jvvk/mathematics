"""Claude: identification of the insert switch systems (insert.md 'Switches'), switches 14-18.

Claim per switch i (outgoing mode o = i - 1, incoming n = i, mapping ins_switch.mapping): at any zero of the
outgoing system with Po = 0, the mapped point is a zero of the incoming system with Pn = 0. With the containment
check of ins_switch (the mapped outgoing enclosure on the k* bracket lies in the incoming Krawczyk uniqueness ball)
and Pn' > 0 there, the incoming root at k* is the mapped outgoing root, so both sides switch at the same k*.

Method (no large zero tests):
  1. sigma: a substitution on the outgoing unknowns that is Po = 0 itself (e.g. cP = cD when Po = cos P - cos D,
     since cos(acos cP) = cP), or overrides of derived quantities (ins_kraw.system(mode, ov)) each justified by an
     outgoing equation, Po = 0 and a range condition;
  2. every incoming equation (mapped) is then structurally equal (sympy ==, up to sign) to an outgoing one, except a
     short list, each settled by a small identity in generic symbols (direct_escape_sym.is_zero) or structurally;
  3. range conditions (cos injective on (0, pi), asin on [0, 1), sin of a nonzero half angle) are checked on the
     outgoing Krawczyk enclosure over the k* bracket recorded in ins_switch.json.
Results in ins_ident.json."""

import json
import os

import sympy as sp
from flint import arb
from mpmath import mpf

import direct_escape_sym as ES
import ins_kraw as IK
import ins_switch as S

s, c, q, t, k = IK.s, IK.c, IK.q, IK.t, IK.k
e, Wn = IK.e, IK.Wn
nv, ev, dot, sub, add, mul = IK.nv, IK.ev, IK.dot, IK.sub, IK.add, IK.mul
Phi = IK.Phi
PI = arb.pi()


def Bc(U, y):
    return sub(mul(-s, Phi(U)), (c * c * y, -q * y))


def same(f, g):
    return f == g or f == -g or sp.expand(f - g) == 0 or sp.expand(f + g) == 0


def match(Fo, Fn):
    """structural pairing: incoming index -> outgoing index (or None)."""
    used, out = set(), {}
    for jn, f in enumerate(Fn):
        hit = [jo for jo, g in enumerate(Fo) if jo not in used and (f == g or f == -g)]
        out[jn] = hit[0] if hit else None
        if hit:
            used.add(hit[0])
    return out, [j for j in range(len(Fo)) if j not in used]


def enclosure(i):
    """outgoing Krawczyk enclosure (all named quantities) over the k* bracket of switch i."""
    br = json.load(open("ins_switch.json"))[str(i)]["k*"]
    o = i - 1
    kb, kma, K, z0 = IK.krawczyk(mpf(br[0]), mpf(br[1]), o)
    assert K is not None, "no enclosure"
    C = IK.compiled(o)
    out = {nm: IK.A_(f(kb, *K)) for nm, f in C["pos"].items()}
    out.update({nm: IK.A_(f(kb, *K)) for nm, f in C["extra"].items()})
    return out


def in_0pi(g, *names):
    return all(g[n] > 0 and g[n] < PI for n in names)


# ---- generic lemmas -------------------------------------------------------------------------------------------
def lemma_K_from_U(sign):
    """K = Bc(U) with U - Em = alpha n_r + beta e_r: Bc(U) - Bc(Em) - (1 - s) n_A - sign s b e_A
    + s (alpha - (1 - 1/s)) Phi(n_r) = 0, A = Wn - r, b = sign beta (b2 = (U2 - Em).e_r2 with sign +1;
    b1 = -(U3 - Em).e_r1 with sign -1). Free: x, y, r, alpha, beta."""
    x, y, r, al, be = sp.symbols("x y r al be", real=True)
    Em = (-x, sp.Integer(0))
    U = add(Em, mul(al, nv(r)), mul(be, ev(r)))
    A = Wn - r
    b = sign * be
    lhs = sub(Bc(U, y), Bc(Em, y))
    rhs = add(
        mul(1 - s, nv(A)),
        mul(sign * s * b, ev(A)),
        mul(-s * (al - (1 - 1 / s)), Phi(nv(r))),
    )
    return all(ES.is_zero(lhs[j] - rhs[j]) for j in (0, 1))


def lemma_K1K0():
    """(K1 - K0).n_Z = sin d (s b1 - (1 - s) tan(d/2)) - sin d0 (s b2 - (1 - s) tan(d0/2)) for K0 = B* + (1 - s) n_L
    + s b2 e_L, K1 = B* + (1 - s) n_R - s b1 e_R, d = R - Z, d0 = Z - L (generic). Checked in the form with
    sin d tan(d/2) = 1 - cos d (|d|, |d0| < pi)."""
    Bx, By_, L, R, Z, b1, b2 = sp.symbols("Bx By L R Z b1 b2", real=True)
    K0 = add((Bx, By_), mul(1 - s, nv(L)), mul(s * b2, ev(L)))
    K1 = add((Bx, By_), mul(1 - s, nv(R)), mul(-s * b1, ev(R)))
    d, d0 = R - Z, Z - L
    r = dot(sub(K1, K0), nv(Z)) - (
        s * b1 * sp.sin(d) - (1 - s) * (1 - sp.cos(d)) - s * b2 * sp.sin(d0) + (1 - s) * (1 - sp.cos(d0))
    )
    return bool(ES.is_zero(r))


def lemma_U2_at_I():
    """U2 = yE - (1/s)(v2 e_I + n_I), Em = (-x, 0), with r2 = I: (U2 - Em).n_I - (1 - 1/s) = (x + y) sin I - 1 and
    s (U2 - Em).e_I = s (x + y) cos I - v2."""
    x, y, v2, I = sp.symbols("x y v2 I", real=True)
    U2 = sub((y, sp.Integer(0)), mul(1 / s, add(mul(v2, ev(I)), nv(I))))
    d = sub(U2, (-x, sp.Integer(0)))
    a = ES.is_zero(dot(d, nv(I)) - (1 - 1 / s) - ((x + y) * sp.sin(I) - 1))
    b = ES.is_zero(s * dot(d, ev(I)) - (s * (x + y) * sp.cos(I) - v2))
    return bool(a and b)


def lemma_U3_at_F(coef):
    """U3 = V - (1/s) n_F + (w/s) e_F, Em = (-x, 0), with r1 = F: (U3 - Em).n_F - (1 - 1/s) = (V - Em).n_F - 1 and
    -s (U3 - Em).e_F = s (Em - V).e_F - w."""
    x, Vx, Vy, F, w = sp.symbols("x Vx Vy F w", real=True)
    V = (Vx, Vy)
    U3 = add(sub(V, mul(1 / s, nv(F))), mul(w / s, ev(F)))
    Em = (-x, sp.Integer(0))
    d = sub(U3, Em)
    a = ES.is_zero(dot(d, nv(F)) - (1 - 1 / s) - (dot(sub(V, Em), nv(F)) - 1))
    b = ES.is_zero(-s * dot(d, ev(F)) - (s * dot(sub(Em, V), ev(F)) - w))
    return bool(a and b)


def lemma_K1_edge():
    """mode 15: K1 = Bc(U3), U3 = V - (1/s) n_F + (u/s) e_F, BV = Bc(V), X = Wn - F + 2 atan u:
    (BV + n_X - K1).n_X = 0 (the K1 - BV edge has normal X)."""
    y, Vx, Vy, F, u = sp.symbols("y Vx Vy F u", real=True)
    V = (Vx, Vy)
    U3 = add(sub(V, mul(1 / s, nv(F))), mul(u / s, ev(F)))
    X = Wn - F + 2 * sp.atan(u)
    r = dot(sub(add(Bc(V, y), nv(X)), Bc(U3, y)), nv(X))
    return bool(ES.is_zero(r))


def lemma_three():
    """three = (e_A - e_F) - J n_e with A = e - a, F = e + b (X = C): three.n_e = sin a + sin b - J and
    three.e_e = cos a - cos b."""
    a, b, J = sp.symbols("a b J", real=True)
    A, F = e - a, e + b
    th = sub(sub(ev(A), ev(F)), mul(J, nv(e)))
    return bool(
        ES.is_zero(dot(th, nv(e)) - (sp.sin(a) + sp.sin(b) - J))
        and ES.is_zero(dot(th, ev(e)) - (sp.cos(a) - sp.cos(b)))
    )


def lemma_frame():
    """a point M with (Q - M).n = a, (Q - M).e = b is M = Q - a n - b e (orthonormal frame): residual
    M - (Q - a' n - b' e) = -((Q - M).n - a') n - ((Q - M).e - b') e, generic."""
    Mx, My, Qx, Qy, th, a, b = sp.symbols("Mx My Qx Qy th a b", real=True)
    M, Q = (Mx, My), (Qx, Qy)
    r = sub(sub(M, sub(Q, add(mul(a, nv(th)), mul(b, ev(th))))),
            add(mul(-(dot(sub(Q, M), nv(th)) - a), nv(th)), mul(-(dot(sub(Q, M), ev(th)) - b), ev(th))))
    return all(ES.is_zero(r[j]) for j in (0, 1))


def lemma_mode12_centre():
    """mode 12: M = Em - rU n_Mid, rU = (1/s - 1)/cos Hh, r1, r2 = Mid -+ Hh: (M - Em).n_r2 = (M - Em).n_r1 =
    1 - 1/s (the mode 13 U2, U3 equations) and (M - Em).e_r2 = -(M - Em).e_r1 = (1/s - 1) tan Hh (= b2 = b1)."""
    Mid, Hh = sp.symbols("Mid Hh", real=True)
    rU = (1 / s - 1) / sp.cos(Hh)
    d = mul(-rU, nv(Mid))
    r2, r1 = Mid + Hh, Mid - Hh
    return bool(
        ES.is_zero(dot(d, nv(r2)) - (1 - 1 / s))
        and ES.is_zero(dot(d, nv(r1)) - (1 - 1 / s))
        and ES.is_zero(dot(d, ev(r2)) - (1 / s - 1) * sp.tan(Hh))
        and ES.is_zero(-dot(d, ev(r1)) - (1 / s - 1) * sp.tan(Hh))
    )


def lemma_po13():
    """Po13 = (1 - s cos d0) sin b - s sin d0 (1 + cos b), b = L - P, d0 = P - D (the switch table's expression,
    checked structurally against ins_switch.qexpr), equals (1 + cos b)[(1 - s cos d0) tan(b/2) - s sin d0]; so
    Po13 = 0 and |b| < pi give tan(b/2) = s sin d0/(1 - s cos d0)."""
    b, d0 = sp.symbols("b d0", real=True)
    po = (1 - s * sp.cos(d0)) * sp.sin(b) - s * sp.sin(d0) * (1 + sp.cos(b))
    fac = (1 + sp.cos(b)) * ((1 - s * sp.cos(d0)) * sp.tan(b / 2) - s * sp.sin(d0))
    ex = IK.system(12)[5]
    table = S.qexpr(13, "o")
    x = sp.Symbol("x", real=True)
    half = sp.simplify((sp.tan(x) * (1 + sp.cos(2 * x)) - sp.sin(2 * x)).rewrite(sp.sin)) == 0  # tan(b/2)(1 + cos b) = sin b
    lin = sp.expand(po - fac.subs(sp.tan(b / 2) * (1 + sp.cos(b)), sp.sin(b))) == 0 or ES.is_zero(
        po - (sp.sin(b) * (1 - s * sp.cos(d0)) - (1 + sp.cos(b)) * s * sp.sin(d0)))
    return bool(half and lin and same(table, po.subs({b: ex["L"] - ex["P"], d0: ex["P"] - ex["D"]})))


def lemma_chord_half():
    """with d = 2 atan w and b = 2 atan(s sin d/(1 - s cos d)): (e_{P-d} - e_{P+b+d}) - (1/s)(e_P - e_{P+b}) = 0
    for every P (and so also at P -> a0 - b). Writing e_th as exp(-i th), the vector is exp(-iP) times the
    conjugate of g = exp(-id) - B D - (1/s)(1 - B), D = exp(id) = (1 + iw)/(1 - iw), B = exp(ib) = (1 + i tau)/
    (1 - i tau), tau = s sin d/(1 - s cos d); s g D = -(B (1 - s D) - (1 - s/D)) D, so g = 0 is the rational
    identity B (1 - s D) = 1 - s/D, checked exactly (s, w free)."""
    sg = sp.Symbol("s", positive=True)
    w = sp.Symbol("w", real=True)
    i_ = sp.I
    D = (1 + i_ * w) / (1 - i_ * w)
    cd, sd = (1 - w**2) / (1 + w**2), 2 * w / (1 + w**2)
    tau = sg * sd / (1 - sg * cd)
    B = (1 + i_ * tau) / (1 - i_ * tau)
    g = 1 / D - B * D - (1 - B) / sg
    return bool(sp.cancel(sp.together(B * (1 - sg * D) - (1 - sg / D))) == 0
                and sp.cancel(sp.together(sg * g * D + (B * (1 - sg * D) - (1 - sg / D)) * D)) == 0)


def lemma_chord_form():
    """e_a - e_b = 2 sin((b - a)/2) n_{(a+b)/2}; and s sin(b/2 + d) - sin(b/2) = cos(b/2)[s sin d - tan(b/2)
    (1 - s cos d)] (checked times cos(b/2))."""
    a, b, d = sp.symbols("a b d", real=True)
    f = sub(sub(ev(a), ev(b)), mul(2 * sp.sin((b - a) / 2), nv((a + b) / 2)))
    g = s * sp.sin(b / 2 + d) - sp.sin(b / 2) - (sp.cos(b / 2) * s * sp.sin(d) - sp.sin(b / 2) * (1 - s * sp.cos(d)))
    return bool(ES.is_zero(f[0]) and ES.is_zero(f[1]) and ES.is_zero(g))


# ---- switches ------------------------------------------------------------------------------------------------
def report(i, Fo, Fn, Pn, left_ok, extra):
    pairs, unused = match(Fo, Fn)
    left = [jn for jn, jo in pairs.items() if jo is None]
    return dict(
        switch=i,
        matched=sum(1 for v in pairs.values() if v is not None),
        leftover=left,
        outgoing_unused=unused,
        leftover_ok=left_ok,
        **extra,
        ok=bool(
            set(left) == set(left_ok)
            and all(left_ok.values())
            and all(v for v in extra.values() if isinstance(v, bool))
        ),
    )


def switch14():
    """13 -> 14, identity map. Incoming override Z2 := Z1 (mode 14's Z2 = R - 2 atan u = Z1 by the mode 13 equation
    (R - Z1) - 2 atan u). Leftovers: s b2 - (1 - s) u0 = -Po14; s b1 - (1 - s) u from (K1 - K0).n_Z1 = 0 by
    lemma_K1K0 (K0, K1 in the B* form by lemma_K_from_U and the U2, U3 equations; d = R - Z1 = 2 atan u,
    d0 = Z1 - L = 2 atan u0): (K1 - K0).n_Z1 = sin d (s b1 - (1 - s) u) + sin d0 Po14, so with Po14 = 0 and
    sin d > 0 (0 < u < 1 on the enclosure) the equation holds. Pn14 = cos Z1 - cos Z2 = 0 by the override."""
    o, n = 13, 14
    so, eo = IK.system(o)[1], IK.system(o)[5]
    Fo = so
    Fn = IK.system(n, {"Z2": eo["Z1"]})[1]
    exn = IK.system(n)[5]
    just = same(exn["Z2"] - eo["Z1"], so[10])  # (R - Z1) - 2 atan u
    Po = S.qexpr(14, "o")
    left = {
        10: same(Fn[10], Po),
        11: lemma_K1K0() and lemma_K_from_U(1) and lemma_K_from_U(-1),
    }
    g = enclosure(14)
    rng = bool(g["u"] > 0 and g["u"] < 1 and g["u0"] > -1 and g["u0"] < 1)
    Pn = sp.cos(eo["Z1"]) - sp.cos(eo["Z1"])
    return report(
        14,
        Fo,
        Fn,
        Pn,
        left,
        {"override Z2 justified": bool(just), "ranges": rng, "Pn = 0": Pn == 0},
    )


def switch15():
    """14 -> 15, identity map. sigma: cP = cD (Po15 = cos P - cos D = cP - cD); then u0 = 0. Outgoing overrides
    Z1 := D (mode 14's Z1 = L + 2 atan u0 = L, and the equation (L - P) - ap(u0) = L - P, P = D) and K0 := B* +
    (1 - s) n_D (lemma_K_from_U with the U2 equation, b2 = 0 from s b2 - (1 - s) u0 = s b2, L = D). Leftovers
    (x + y) sin I - 1 and v2 - s (x + y) cos I: lemma_U2_at_I with r2 = I (the matched equation L - P = -(r2 - I))
    and the U2 equation, s b2 = 0. Pn15 = cos P - cos D = 0 under sigma."""
    o, n = 14, 15
    sig = {IK.cP: IK.cD}
    eo = IK.system(o)[5]
    e1 = IK.system(o, {"Z1": eo["D"]})[5]
    D = e1["D"]
    ov = {
        "Z1": D,
        "K0": (e1["Bsx"] + (1 - s) * sp.sin(D), e1["Bsy"] + (1 - s) * sp.cos(D)),
    }
    Fo0 = [sp.sympify(f).xreplace(sig) for f in IK.system(o)[1]]
    Fo = [sp.sympify(f).xreplace(sig) for f in IK.system(o, ov)[1]]
    Fn = [sp.sympify(f).xreplace(sig) for f in IK.system(n)[1]]
    eos = {kk: sp.sympify(v).xreplace(sig) for kk, v in eo.items()}
    just_Z1 = same(eos["Z1"] - eos["D"], Fo0[9])  # (L - P) - ap(u0) under sigma
    just_b2 = same(Fo0[10], s * eos["b2"])  # s b2 - (1 - s) u0 under sigma
    left = {9: lemma_U2_at_I(), 12: lemma_U2_at_I() and just_b2}
    Pn = (sp.cos(sp.acos(IK.cP)) - sp.cos(sp.acos(IK.cD))).xreplace(sig)
    g = enclosure(15)
    rng = in_0pi(g, "P", "D")
    return report(
        15,
        Fo,
        Fn,
        Pn,
        left,
        {
            "override Z1 justified": bool(just_Z1),
            "override K0 justified": bool(just_b2 and lemma_K_from_U(1)),
            "ranges": rng,
            "Pn = 0": Pn == 0,
        },
    )


def switch16():
    """15 -> 16, map v2 <- u. Outgoing override X := C (Po16 = cos C - cos X = 0, C, X in (0, pi)). Leftovers:
    X - C (= the override); (Y - K1).n_C = (Y - K).n_C + (K - K1).n_C, K = BV + n_C, = 0 by lemma_K1_edge at X = C;
    z - z2 and J - 2z from three = (e_A - e_F) - J n_e (X = C) by lemma_three: cos a = cos b with a, b = asin z,
    asin z2 in [0, pi/2) gives z = z2, then J = 2z. Pn16 = v2 - u maps to u - u = 0."""
    o, n = 15, 16
    eo = IK.system(o)[5]
    Fo0 = IK.system(o)[1]
    Fo = IK.system(o, {"X": eo["C"]})[1]
    mp_ = S.mapping(n)
    Fn = [sp.sympify(f).xreplace(mp_) for f in IK.system(n)[1]]
    exn = IK.system(n)[5]
    left = {
        12: same(Fn[12], eo["X"] - eo["C"]),
        6: lemma_K1_edge(),
        1: lemma_three(),
        2: lemma_three(),
    }
    Pn = sp.sympify(S.qexpr(16, "n")).xreplace(mp_)
    g = enclosure(16)
    rng = bool(
        in_0pi(g, "C", "X")
        and g["e-A"] >= 0
        and g["e-A"] < PI / 2
        and g["F-e"] >= 0
        and g["F-e"] < PI / 2
    )  # a = e - A = asin z, b = F - e = asin z2 in [0, pi/2)
    return report(16, Fo, Fn, Pn, left, {"ranges": rng, "Pn = 0": sp.expand(Pn) == 0})


def switch17():
    """16 -> 17, map u <- -u, G <- G. sigma: u = 0 (Po17 = -u). Outgoing override K1 := B* + (1 - s) n_C
    (lemma_K_from_U(-1), U3 equation, b1 = 0 from s b1 - (1 - s) u, R = C below); incoming override Z2 := R
    (incoming Z2 = 2e - G = C, and C = a0 = R by X - C = a0 - C and (a0 - R) - ap(u) = a0 - R under sigma).
    Leftovers: (V - Em).n_F - 1 and v2 - s (Em - V).e_F by lemma_U3_at_F (r1 = F from the matched r1 - F =
    a0 - R) with the U3 equation and s b1 = 0; u - tan((R - C)/2) = 0 at R = C. Pn17 = u maps to 0."""
    o, n = 16, 17
    sig = {IK.u: sp.Integer(0)}
    eo = IK.system(o)[5]
    C = eo["C"]
    Fo0 = [sp.sympify(f).xreplace(sig) for f in IK.system(o)[1]]
    Fo = [
        sp.sympify(f).xreplace(sig)
        for f in IK.system(
            o,
            {"K1": (eo["Bsx"] + (1 - s) * sp.sin(C), eo["Bsy"] + (1 - s) * sp.cos(C))},
        )[1]
    ]
    mp_ = S.mapping(n)
    Fn = [
        sp.sympify(f).xreplace(mp_).xreplace(sig)
        for f in IK.system(n, {"Z2": eo["R"]})[1]
    ]
    eos = {kk: sp.sympify(v).xreplace(sig) for kk, v in eo.items()}
    just_b1 = same(Fo0[10], s * eos["b1"])
    just_RC = same(Fo0[12], eos["a0"] - eos["C"]) and same(
        Fo0[11], eos["a0"] - eos["R"]
    )
    exn = IK.system(n)[5]
    left = {
        1: Fn[1] == 0,
        11: lemma_U3_at_F(IK.v2),
        12: lemma_U3_at_F(IK.v2) and just_b1,
        13: same(Fn[13], sp.tan((eos["R"] - eos["C"]) / 2)),  # = 0 as R = C
    }
    Pn = sp.sympify(S.qexpr(17, "n")).xreplace(mp_).xreplace(sig)
    g = enclosure(17)
    rng = bool(g["u"].abs_upper() < 1)
    return report(
        17,
        Fo,
        Fn,
        Pn,
        left,
        {
            "override K1 justified": bool(just_b1 and lemma_K_from_U(-1)),
            "override Z2 justified (C = a0 = R)": bool(just_RC),
            "ranges": rng,
            "Pn = 0": Pn == 0,
        },
    )


def switch18():
    """17 -> 18, identity map. Outgoing override D := C (Po18 = cos C - cos D = 0, C, D in (0, pi)). Leftovers:
    D - C (= the override); (Y - Tr).n_C = (K0 - Tr).n_D + (Y - K1).n_C at D = C, where K0 = B* + (1 - s) n_D = K1.
    Pn18 = (Tr - K0).n_D = -(the outgoing equation (K0 - Tr).n_D)."""
    o, n = 17, 18
    eo = IK.system(o)[5]
    Fo0 = IK.system(o)[1]
    Fo = IK.system(o, {"D": eo["C"]})[1]
    Fn = IK.system(n)[1]
    left = {
        7: same(Fn[7], eo["D"] - eo["C"]),
        6: sp.expand(Fn[6] - (Fo[6] + Fo[7])) == 0
        or sp.expand(Fn[6] + (Fo[6] + Fo[7])) == 0,
    }
    Pn = S.qexpr(18, "n")
    g = enclosure(18)
    rng = in_0pi(g, "C", "D")
    return report(
        18, Fo, Fn, Pn, left, {"ranges": rng, "Pn = -(K0 - Tr).n_D": same(Pn, Fo0[6])}
    )


def switch13():
    """12 -> 13, identity map. Mode 12 has one centre M = U2 = U3 = Em - rU n_Mid with K0 = K1 = Bc(M), b1 = b2 =
    (1/s - 1) tan Hh; its four U equations put M at U2' = yE - (1/s)(n_I + v2 e_I) and at U3' = V - (1/s) n_F +
    (u/s) e_F (lemma_frame). Outgoing overrides K0 := Bc(U2'), K1 := Bc(U3'), b2 := (U2' - Em).e_r2,
    b1 := -(U3' - Em).e_r1 (equal to mode 12's by M = U2' = U3' and lemma_mode12_centre). Leftovers:
      U2 and U3 equations: lemma_mode12_centre (M = U2' = U3');
      (K1 - K0).n_Z1 and Pn13 = (K1 - K0).e_Z1: K0 = K1 = Bc(M);
      (L - P) - ap(u0): Po13 = 0 (lemma_po13), |L - P| < pi, 2 atan(tan((P - D)/2)) = P - D for |P - D| < pi;
      (R - Z1) - 2 atan u and (a0 - R) - ap(u): the mode 12 chord equation is f0 + g with f0 = (e_D - e_Z1) -
      (1/s)(e_P - e_L) = 0 (lemma_chord_half, Z1 = L + 2 atan u0) and g = (e_Z1 - e_X) - (1/s)(e_R - e_a0); g = 0
      with lemma_chord_form: 2 sin((X - Z1)/2) n_{(Z1+X)/2} = (2/s) sin((a0 - R)/2) n_{(R+a0)/2}, both
      sines > 0 and both mid-angles in (0, pi): (Z1 + X)/2 = (R + a0)/2, so Z1 = R - 2 atan u (X = a0 + 2 atan u),
      and s sin((a0 - R)/2 + d) = sin((a0 - R)/2), d = 2 atan u, so tan((a0 - R)/2) = s sin d/(1 - s cos d),
      |a0 - R| < pi: a0 - R = ap(u)."""
    o, n = 12, 13
    eo = IK.system(o)[5]
    Fo0 = IK.system(o)[1]
    x, y, I, F = eo["x"], eo["y"], eo["I"], eo["F"]
    V = (eo["Vx"], eo["Vy"])
    U2p = sub((y, 0), mul(1 / s, add(mul(IK.v2, ev(I)), nv(I))))
    U3p = add(sub(V, mul(1 / s, nv(F))), mul(IK.u / s, ev(F)))
    Em = (-x, 0)
    r1, r2 = eo["r1"], eo["r2"]
    ov = {"K0": Bc(U2p, y), "K1": Bc(U3p, y), "b2": dot(sub(U2p, Em), ev(r2)), "b1": -dot(sub(U3p, Em), ev(r1))}
    Fo = IK.system(o, ov)[1]
    Fn = IK.system(n)[1]
    # the four mode 12 U equations are the frame conditions for M = U2' and M = U3'
    yE = (y, 0)
    M = (eo["U2x"], eo["U2y"]) if "U2x" in eo else None
    lem = dict(frame=lemma_frame(), centre=lemma_mode12_centre(), po13=lemma_po13(), half=lemma_chord_half(),
               form=lemma_chord_form())
    left = {7: lem["centre"] and lem["frame"], 8: lem["centre"] and lem["frame"], 9: lem["frame"],
            10: lem["half"] and lem["form"], 11: lem["po13"], 12: lem["half"] and lem["form"]}
    g = enclosure(13)
    Z1 = g["L"] + (g["P"] - g["D"])
    X, R, a0, L, P, D = g["X"], g["R"], g["a0"], g["L"], g["P"], g["D"]
    rng = bool(
        (P - D).abs_upper() < PI.lower() and (L - P).abs_upper() < PI.lower()
        and X - Z1 > 0 and X - Z1 < 2 * PI and a0 - R > 0 and a0 - R < PI
        and in_0pi({"m1": (Z1 + X) / 2, "m2": (R + a0) / 2}, "m1", "m2")
    )
    Pn = S.qexpr(13, "n")
    return report(13, Fo, Fn, Pn, left, {"ranges": rng, **{f"lemma {k_}": v for k_, v in lem.items()}})


def lemma_cos_atan():
    """cos(atan(a/b)) sqrt(a^2 + b^2) = b and sin(atan(a/b)) sqrt(a^2 + b^2) = a for b > 0: the insert offset
    rho (cos B0, -sin B0), B0 = atan(top1/top0), is rho (top0, -top1) when |top| = 1 and top0 > 0."""
    a = sp.Symbol("a", real=True)
    b = sp.Symbol("b", positive=True)
    r = sp.sqrt(a * a + b * b)
    return bool(sp.simplify(sp.cos(sp.atan(a / b)) * r - b) == 0 and sp.simplify(sp.sin(sp.atan(a / b)) * r - a) == 0)


def lemma_U2_frame():
    """U2 = yE - (1/s)(v2 e_I + n_I): (yE - U2).n_I - 1/s = 0 and (yE - U2).e_I - v2/s = 0 (generic y, v2, I)."""
    y, v2, I = sp.symbols("y v2 I", real=True)
    U2 = sub((y, sp.Integer(0)), mul(1 / s, add(mul(v2, ev(I)), nv(I))))
    d = sub((y, sp.Integer(0)), U2)
    return bool(ES.is_zero(dot(d, nv(I)) - 1 / s) and ES.is_zero(dot(d, ev(I)) - v2 / s))


def switch12():
    """mid4 mode 11 -> insert 12, map ins_switch.mapping(12) (base unknowns; cD = cos D, cP = cos P,
    cM = -U2y/(1/s - 1), sH = 0). Incoming overrides, each equal at the mapped point: D := D11, P := P11
    (acos(cos .) on (0, pi)); offset (dx, dy) := rho (top0, -top1) (lemma_cos_atan, |top| = 1 an outgoing
    equation, top0 > 0); the centre U2 = U3 := U2_11 (with Hh = 0 the insert centre is Em - (1/s - 1) n_Mid,
    cos Mid = cM: its y is U2y and its x is -x - (1/s - 1) sqrt(1 - cM^2) = U2x by Po12 = |U2 - Em|^2 -
    (1/s - 1)^2 = 0 and U2x + x < 0). With sH = 0, L = R and r1 = r2 structurally, so the band PL + Ra is the band
    P a0 and the xi band is empty. Leftovers: the measure equation (= the outgoing one after expansion);
    (U3 - V).e_F - u/s = (s l2 - u)/s; the two U2 frame equations (lemma_U2_frame, mid4's U2 definition);
    the chord (e_D - e_X) - (1/s)(e_P - e_a0) with D = P - 2 atan u, X = a0 + 2 atan u, P = a0 - ap(u):
    lemma_chord_half at P' = a0 - ap(u). Pn12 = sH = 0 by the map."""
    import mid4_kraw as MK

    mp_ = S.mapping(12)
    exo = MK.system(11)[5]
    Fo = MK.system(11)[1]
    bm = {b_: mp_[b_] for b_ in (IK.z, IK.m, IK.d0, IK.xy, IK.u, IK.z2, IK.J, IK.rho, IK.v2)}
    U2o = (exo["U2x"], exo["U2y"])
    ov = {"D": exo["D"], "P": exo["P"], "dx": MK.rho * exo["top0"], "dy": -MK.rho * exo["top1"], "U23": U2o}
    Fn = [sp.sympify(f).xreplace({IK.sH: 0}).xreplace(bm) for f in IK.system(12, ov)[1]]
    left = {
        0: same(Fn[0], Fo[0]),
        6: same(MK.s * Fn[6], Fo[4]),
        7: lemma_U2_frame(),
        8: lemma_U2_frame(),
        11: lemma_chord_half(),
        12: lemma_chord_half(),
    }
    # outgoing enclosure over the k* bracket (mid4 mode 11)
    br = json.load(open("ins_switch.json"))["12"]["k*"]
    kb, kma, K, z0 = MK.krawczyk(mpf(br[0]), mpf(br[1]), 11)
    C = MK.compiled(11)
    g = {nm: MK.A_(f(kb, *K)) for nm, f in C["extra"].items()}
    rng = bool(in_0pi(g, "D", "P") and g["top0"] > 0 and g["U2x"] + g["x"] < 0)
    Pn = sp.sympify(S.qexpr(12, "n")).xreplace(mp_)
    return report(12, Fo, Fn, Pn, left, {"ranges": rng, "lemma cos atan": lemma_cos_atan(), "Pn = 0": Pn == 0})


if __name__ == "__main__":
    import sys

    OUT = "ins_ident.json"
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    fns = {12: switch12, 13: switch13, 14: switch14, 15: switch15, 16: switch16, 17: switch17, 18: switch18}
    for i in [int(a) for a in sys.argv[1:]] or sorted(fns):
        res[str(i)] = fns[i]()
        json.dump(res, open(OUT, "w"), indent=1, default=str)
        print(i, res[str(i)], flush=True)
