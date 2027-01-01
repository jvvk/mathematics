"""Claude: the mid4 marks in generic symbols. mid4_escape_sym's versions substitute the full mode systems and are
too large for sympy; each identity below holds with the named quantities as free symbols, and mid4_kraw's
definitions are an instance of it (same formulas for U2, K0, l2, X, D, I; the free symbols take the values of
mid4_kraw's expressions). Zero test: direct_escape_sym.is_zero (half-angle rational substitution first)."""

import json

import sympy as sp

import direct_escape_sym as ES
import mid4_kraw as MK

s, c, q, t, Wn = MK.s, MK.c, MK.q, MK.t, MK.Wn
nv, ev, dot, sub, add, mul = MK.nv, MK.ev, MK.dot, MK.sub, MK.add, MK.mul
Phi = lambda P: (s * P[0] + c * P[1], c * P[0] - s * P[1])


def U2_of(y, vv2, I):
    return sub((y, 0), mul(1 / s, add(mul(vv2, ev(I)), nv(I))))


def K0_of(U2, y):
    return sub(mul(-s, Phi(U2)), (c * c * y, -q * y))


def mode7_mark(cf=1):
    """mode 7, u = X + pi, (V, E', K0): value - 1 - (s l2 - u) sin(2 atan u) = s cos(2 atan u) E,
    E = (V - U2).n_F - 1/s (a mode 7 equation). Free: V (local), y, F, P (I = Wn - P), u; X = Wn - F + 2 atan u,
    U2 with vv2 = u, l2 = (U2 - V).e_F."""
    Vx, Vy, y, F, Pa, uu = sp.symbols("Vx Vy y F Pa uu", real=True)
    dl = 2 * sp.atan(uu)
    X = Wn - F + dl
    U2 = U2_of(y, uu, Wn - Pa)
    Vl = (Vx, Vy)
    l2 = dot(sub(U2, Vl), ev(F))
    E = dot(sub(Vl, U2), nv(F)) - 1 / s
    P = {"V": (-Vx, Vy), "E'": (-y, 0), "K0": K0_of(U2, y)}
    r = ES.value(("V", "E'", "K0"), X + sp.pi, P, {}) - (s * l2 - uu) * sp.sin(dl) - cf * s * sp.cos(dl) * E
    return bool(ES.is_zero(r))


def mode11_mark(sign=-1):
    """mode 11, u = D + pi, (E', E', K0): value - 1 = (v2 - u) cos(I + D - t). Free: y, P, u, v2; D = P - 2 atan u,
    I = Wn - P."""
    y, Pa, uu, v2 = sp.symbols("y Pa uu v2", real=True)
    D = Pa - 2 * sp.atan(uu)
    I = Wn - Pa
    U2 = U2_of(y, v2, I)
    P = {"E'": (-y, 0), "K0": K0_of(U2, y)}
    r = ES.value(("E'", "E'", "K0"), D + sp.pi, P, {}) - (v2 - uu) * sp.cos(I + D + sign * t)
    return bool(ES.is_zero(r))


def top9(kv="0.425"):
    """mode 9: the full left suffix (p0 .. down) is top - three, and the full right suffix (j .. down) is
    (top0, -top1) - (three0, -three1), top = (cos A + q p, c^2 p - sin A) (H = A in 9), three the mode 9 vector
    equation (e_A - e_F) - (J n_e + s (e_{Wn - X1} - e_{Wn - X})). Free: S, D, X, X1, P, p, J, A, F; a0 = Wn - F, I = Wn - P;
    j and Z (the down share) by mid4_kraw's formulas from the measure (bands SD, XX, Pa; Mab empty as b = a).
    The list order comes from the root at kv (mid4_lower_sym.lists_at, same elements)."""
    import types

    from mpmath import mpf

    import mid4_lower_sym as MLS

    S, D, X, X1, Pa, p, J, A, F = sp.symbols("S D X X1 Pa p J A F", real=True)
    a0 = Wn - F  # mid4_kraw's definition (the only relation the identity needs)
    I = Wn - Pa
    Iv = MK.Iv
    I12 = Iv(S, D, -t)
    Mv = [I12[0], I12[1]]
    for lo, hi, dens in ((X, X1, sp.Integer(1)), (Pa, a0, 1 / s)):
        iv = Iv(lo, hi, -t)
        Mv[0] += dens * iv[0]
        Mv[1] += dens * iv[1]
    j = (sp.cos(I) - c * Mv[0] - s * I12[1]) / s
    Zd = sp.sin(I) - c * Mv[1] + s * I12[0]
    gex = dict(S=S, D=D, X=X, X1=X1, P=Pa, a0=a0, p=p, j=j, J=J, Z=Zd)
    # numeric values of the free symbols at the root (for the list order only)
    Z9, eqs9, signs, pos, zok, ex9 = MK.system(9)
    root = MK.point(mpf(kv), 9)
    sub = dict(zip(MK.UNK[9], [sp.Float(str(v), 45) for v in root]))
    sub[MK.k] = sp.Float(kv, 45)
    num = {sym: sp.Float(sp.N(ex9[nm].subs(sub), 40), 40) for sym, nm in
           ((S, "S"), (D, "D"), (X, "X"), (X1, "X1"), (Pa, "P"), (p, "p"), (J, "J"), (A, "A"), (F, "F"))}
    num[MK.k] = sub[MK.k]
    gsys = lambda mode: (None, None, None, None, None, gex)
    saved = MLS.DK
    MLS.DK = types.SimpleNamespace(system=gsys, point=MK.point, UNK=MK.UNK, k=MK.k, z=MK.z, v0=MK.v0s)
    try:
        _, _, ex, side_l, down = MLS.lists_at(9, num)
    finally:
        MLS.DK = saved
    e = MK.e
    three = sub_ = (
        sp.cos(A) - sp.cos(F) - J * sp.sin(e) - s * (sp.cos(Wn - X1) - sp.cos(Wn - X)),
        -sp.sin(A) + sp.sin(F) - J * sp.cos(e) - s * (-sp.sin(Wn - X1) + sp.sin(Wn - X)),
    )
    top = (sp.cos(A) + q * p, c * c * p - sp.sin(A))
    Lx, Ly = MLS.suffix("L", side_l["L"], 0, down, ex)
    Rx, Ry = MLS.suffix("R", side_l["R"], 0, down, ex)
    resL = [Lx - top[0] + three[0], Ly - top[1] + three[1]]
    resR = [Rx - top[0] + three[0], Ry + top[1] - three[1]]
    numL = [float(sp.N(r.subs(num), 30)) for r in resL + resR]
    return {"numeric at root": numL, "L": all(ES.is_zero(r) for r in resL), "R": all(ES.is_zero(r) for r in resR)}


if __name__ == "__main__":
    res = {"mode7_mark": mode7_mark(), "mode11_mark": mode11_mark()}
    # controls: a wrong coefficient / sign must be rejected
    res["top9"] = top9()
    res["controls rejected"] = [not mode7_mark(cf=1 / s), not mode11_mark(sign=1)]
    print(res, flush=True)
    json.dump(res, open("mid4_generic_sym.json", "w"), indent=1)
