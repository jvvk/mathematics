"""Claude: exact proofs for ins_escape (insert.md, modes 12-18), over generic symbols. Each relation used is a line of
ins_kraw.system by construction (named below), so the identities hold for every k and every point of every box.
  Bc(U) = -s Phi(U) - B_y, B_y = (c^2 y, -q y), Phi(P) = (s P0 + c P1, c P0 - s P1)           [ins_kraw: Bc]
  K0 = Bc(U2) (12-14), K1 = Bc(U3) (13-16; 12: K0 = K1 = Bc(U2), U2 = U3), BV = Bc(V), B* = Bc(Em), Em = (-x, 0)
Normals of direct_escape: P at pi/2 - t weight s, Q at -t weight c, N at pi weight 1; value(u) = sum w (point.n or
centre.n + r) - 1 with n_phi = (sin phi, cos phi); left elements mirrored (x -> -x).
Checks: rows (value = 0 for all u), the excess rows (value = (1/s - 1)(1 - cos h) + b sin h), the three marks of
mid4 (u = 0, pi + t, pi/2 + t: by the definitions of Y, h, Tr and equation c x + V.n_e = 1), the mode 13 mark."""

import json

import sympy as sp

t, u, x, y, v, d0, G, dx, dy, ux, uy, wx, wy, Vx, Vy = sp.symbols(
    "t u x y v d0 G dx dy ux uy wx wy Vx Vy", real=True
)
s, c = sp.sin(t), sp.cos(t)
q = s * c
ALPHA = [(sp.pi / 2 - t, s), (-t, c), (sp.pi, sp.Integer(1))]
nv = lambda a: (sp.sin(a), sp.cos(a))
ev = lambda a: (sp.cos(a), -sp.sin(a))
dot = lambda a, b: a[0] * b[0] + a[1] * b[1]
Phi = lambda P: (s * P[0] + c * P[1], c * P[0] - s * P[1])
By = (c * c * y, -q * y)
Bc = lambda U: (-s * Phi(U)[0] - By[0], -s * Phi(U)[1] - By[1])
mir = lambda P: (-P[0], P[1])


def value(els, uu):
    """els: three (kind, data): ('pt', P) or ('arc', (C, r)); global coordinates."""
    out = -sp.Integer(1)
    for (al, w), (kind, dat) in zip(ALPHA, els):
        n = nv(al + uu)
        out += w * (dot(dat, n) if kind == "pt" else dot(dat[0], n) + dat[1])
    return out


def zero(e):
    e = sp.expand(sp.expand_trig(e))
    return e == 0 or sp.simplify(e) == 0


def rows():
    U2, U3, V = (ux, uy), (wx, wy), (Vx, Vy)
    Em = (-x, sp.Integer(0))
    E, Ep = (x, sp.Integer(0)), (-y, sp.Integer(0))
    out = {}
    # (U2, E', K0): P on the mirrored 1/s arc about U2, Q on E', N on K0 = Bc(U2); likewise U3 / K1, V / BV
    out["U2,E',K0"] = zero(
        value([("arc", (mir(U2), 1 / s)), ("pt", Ep), ("pt", Bc(U2))], u)
    )
    out["U3,E',K1"] = zero(
        value([("arc", (mir(U3), 1 / s)), ("pt", Ep), ("pt", Bc(U3))], u)
    )
    out["V,E',BV"] = zero(
        value([("pt", mir(V)), ("pt", Ep), ("arc", (Bc(V), sp.Integer(1)))], u)
    )
    # (unit, E', B*): P on the unit arc about mirrored Em = E, N on the arc about B* = Bc(Em) radius 1 - s
    out["unit,E',B*"] = zero(
        value(
            [("arc", (mir(Em), sp.Integer(1))), ("pt", Ep), ("arc", (Bc(Em), 1 - s))], u
        )
    )
    # (E, E, unit): N on the unit arc about E
    out["E,E,unit"] = zero(
        value([("pt", E), ("pt", E), ("arc", (E, sp.Integer(1)))], u)
    )
    return out


def excess():
    """N on the mirrored 1/s arc next to the unit arc, P and Q on E. The arcs share the tangent at angle r (local):
    U = Em + (1 - 1/s) n_r + b e_r (U2: r = r2, h = v - r2, the b2 sign; U3: r = r1, h = r1 - v, b1 = -(U3 - Em).e_r1
    so U3 = Em + (1 - 1/s) n_r1 - b1 e_r1). These are the equations (U - Em).n_r = 1 - 1/s and the definitions of b1,
    b2 in ins_kraw.system. N at local angle v (global -v): u = -v - pi. value = (1/s - 1)(1 - cos h) + b sin h."""
    r, b = sp.symbols("r b", real=True)
    Em, E = (-x, sp.Integer(0)), (x, sp.Integer(0))
    out = {}
    for nm, sg, h in (("U2", 1, v - r), ("U3", -1, r - v)):
        U = (
            Em[0] + (1 - 1 / s) * nv(r)[0] + sg * b * ev(r)[0],
            Em[1] + (1 - 1 / s) * nv(r)[1] + sg * b * ev(r)[1],
        )
        val = value([("pt", E), ("pt", E), ("arc", (mir(U), 1 / s))], -v - sp.pi)
        out["excess " + nm] = zero(
            val - ((1 / s - 1) * (1 - sp.cos(h)) + b * sp.sin(h))
        )
    return out


def marks():
    """u = 0 (Y, T, E'): Y = (x, 0) - d0 e_G, T = (0, h). Value - 1 = ... ; checked as stated in middle.md (4)."""
    h = (1 - s * (y + dx)) / c - dy
    T, Tr = (sp.Integer(0), h), (dx, h + dy)
    Y = (x - d0 * ev(G)[0], -d0 * ev(G)[1])
    E, Ep = (x, sp.Integer(0)), (-y, sp.Integer(0))
    V = (Vx, Vy)
    e = sp.pi / 2 - t
    eq2 = c * x + dot(V, nv(e)) - 1
    out = {}
    out["u=pi+t E',E',Tr"] = zero(
        value([("pt", Ep), ("pt", Ep), ("pt", Tr)], sp.pi + t)
    )
    out["u=pi/2+t E',E,V"] = zero(
        value([("pt", Ep), ("pt", E), ("pt", mir(V))], sp.pi / 2 + t) - eq2
    )
    # x - y = k/(1 + c) - d0 v0/c + dx + dy/k (ins_kraw: xmy), v0 = sin(G - e), k = tan t (direct_kraw: t = atan k)
    kk = s / c
    xmy = kk / (1 + c) - d0 * sp.sin(G - e) / c + dx + dy / kk
    out["u=0 Y,T,E'"] = zero(value([("pt", Y), ("pt", T), ("pt", Ep)], sp.Integer(0)).subs(x, y + xmy))
    return out


def mode13_mark():
    """mode 13, u = Z1 + pi: P on the unit arc about E, Q on E', N on K0 = Bc(U2), U2 = Em + (1 - 1/s) n_r2
    + b2 e_r2 (local; as in excess), L = W - r2, Z1 = L + h. value - 1 = sin h (s b2 - (1 - s) tan(h/2))."""
    r, b, m = sp.symbols("r b m", real=True)
    h = 2 * m  # h = 2 atan u0, so tan(h/2) = u0
    W = sp.pi / 2 + t
    Em, E, Ep = (-x, sp.Integer(0)), (x, sp.Integer(0)), (-y, sp.Integer(0))
    U2 = (
        Em[0] + (1 - 1 / s) * nv(r)[0] + b * ev(r)[0],
        Em[1] + (1 - 1 / s) * nv(r)[1] + b * ev(r)[1],
    )
    Z1 = W - r + h
    val = value([("arc", (E, sp.Integer(1))), ("pt", Ep), ("pt", Bc(U2))], Z1 + sp.pi)
    tgt = sp.sin(h) * (s * b - (1 - s) * sp.tan(h / 2))
    return {"mode13 mark": zero(val - tgt)}


def frows_sym():
    """the excess rows of ins_escape.frows: value - 1 - sin h (w - k tan(h/2)) = 0, h = 2m (generic symbols)."""
    r, b, m, v2, w, F, I, D, Fy = sp.symbols("r b m v2 w F I D F_y", real=True)
    h = 2 * m
    W = sp.pi / 2 + t
    Em, E, Ep = (-x, sp.Integer(0)), (x, sp.Integer(0)), (-y, sp.Integer(0))
    unit = ("arc", (E, sp.Integer(1)))
    out = {}
    # X1: K0 = Bc(U2), U2 = (y, 0) - (v2 e_I + n_I)/s (local), P = W - I; N at phi = P - h
    U2 = (y - (v2 * ev(I)[0] + nv(I)[0]) / s, -(v2 * ev(I)[1] + nv(I)[1]) / s)
    P = W - I
    val = value([("pt", Ep), ("pt", Ep), ("pt", Bc(U2))], P - h - sp.pi)
    out["X1"] = zero(val - sp.sin(h) * (v2 - sp.tan(m)))
    # X2: K0 = Bc(U2), U2 = Em + (1 - 1/s) n_r + b e_r, L = W - r; N at L + h (P on the unit arc)
    U2 = (Em[0] + (1 - 1 / s) * nv(r)[0] + b * ev(r)[0], Em[1] + (1 - 1 / s) * nv(r)[1] + b * ev(r)[1])
    val = value([unit, ("pt", Ep), ("pt", Bc(U2))], W - r + h - sp.pi)
    out["X2"] = zero(val - sp.sin(h) * (s * b - (1 - s) * sp.tan(m)))
    # X3: K1 = Bc(U3), U3 = Em + (1 - 1/s) n_r - b e_r, R = W - r; N at R - h
    U3 = (Em[0] + (1 - 1 / s) * nv(r)[0] - b * ev(r)[0], Em[1] + (1 - 1 / s) * nv(r)[1] - b * ev(r)[1])
    val = value([unit, ("pt", Ep), ("pt", Bc(U3))], W - r - h - sp.pi)
    out["X3"] = zero(val - sp.sin(h) * (s * b - (1 - s) * sp.tan(m)))
    # X4: Tr = K0 - w e_D, K0 = B* + (1 - s) n_D, B* = Bc(Em); N at D - h
    Bs = Bc(Em)
    K0 = (Bs[0] + (1 - s) * nv(D)[0], Bs[1] + (1 - s) * nv(D)[1])
    nu = sp.Symbol("nu", real=True)
    Tr = (K0[0] - w * ev(D)[0] + nu * nv(D)[0], K0[1] - w * ev(D)[1] + nu * nv(D)[1])
    val = value([unit, ("pt", Ep), ("pt", Tr)], D - h - sp.pi)
    out["X4"] = zero(val - sp.sin(h) * (w - (1 - s) * sp.tan(m)) - nu * sp.cos(h))
    # X5 (16): K1 = Bc(U3), U3 = V - n_F/s + (v2/s) e_F (local V = (Vx, Vy)), a0 = W - F; N at a0 + h
    V = (Vx, Vy)
    U3 = (V[0] - nv(F)[0] / s + v2 / s * ev(F)[0], V[1] - nv(F)[1] / s + v2 / s * ev(F)[1])
    val = value([("pt", mir(V)), ("pt", Ep), ("pt", Bc(U3))], W - F + h - sp.pi)
    out["X5"] = zero(val - sp.sin(h) * (v2 - sp.tan(m)))
    return out


if __name__ == "__main__":
    res = {}
    for f in (rows, excess, marks, mode13_mark, frows_sym):
        r = f()
        res.update(
            {kk: (vv if isinstance(vv, bool) else str(vv)) for kk, vv in r.items()}
        )
        print(f.__name__, r, flush=True)
    json.dump(res, open("ins_escape_sym.json", "w"), indent=1)
