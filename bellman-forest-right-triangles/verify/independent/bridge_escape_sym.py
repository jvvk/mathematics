"""Claude: exact proofs for bridge_escape (bridge.md mode 19), over generic symbols, with the value() of
ins_escape_sym (normals P at pi/2 - t weight s, Q at -t weight c, N at pi weight 1; left elements mirrored).
Relations used, each a line of bridge_kraw.system:
  Y = E + Delta, Delta = -d0 e_G + (n_G - n_H - u e_H)/c; the c-arc centre Yc = Y + d0 e_G - n_G/c = E - (n_H + u e_H)/c
  K = Em + n_B + u e_B (left local), B = b - dl, u = tan(dl/2), H = pi - t - b
  V - Em = n_F - w e_F (two equations), w = tan(asin(z)/2), F = e + asin z: gives c x + V.n_e = 1 (checked here)
  x - y = k/(1 + c) - Delta.n_e/c + dx + dy/k, h = (1 - s(y + dx))/c - dy, Tr = (dx, h + dy).
Rows: (E, E, unit) and (E, carc, K), value 0 for every u. Marks: u = 0 (Y, T, E'), u = pi + t (E', E', Tr),
u = pi/2 + t (E', E, V). Controls: a wrong radius (1/s for 1/c) and a wrong sign of u in K must fail."""

import json

import sympy as sp

import ins_escape_sym as IS

t, x, y, uu = IS.t, IS.x, IS.y, IS.u
s, c = IS.s, IS.c
nv, ev, dot, mir, value = IS.nv, IS.ev, IS.dot, IS.mir, IS.value
b, dl, d0, dx, dy, a, Vx, Vy, w = sp.symbols("b dl d0 dx dy a Vx Vy w", real=True)
zero = IS.zero


def cx0(e):
    import cx_zero as CZ

    return zero(e) or CZ.cx_zero(e)


def row_carc(radius=None, usign=1):
    u = sp.tan(dl / 2)
    B, H = b - dl, sp.pi - t - b
    E = (x, sp.Integer(0))
    Em = (-x, sp.Integer(0))
    Yc = (x - (nv(H)[0] + u * ev(H)[0]) / c, -(nv(H)[1] + u * ev(H)[1]) / c)
    K = (
        Em[0] + nv(B)[0] + usign * u * ev(B)[0],
        Em[1] + nv(B)[1] + usign * u * ev(B)[1],
    )
    r = radius if radius is not None else 1 / c
    return cx0(value([("pt", E), ("arc", (Yc, r)), ("pt", mir(K))], uu))


def yc_identity():
    """Yc = Y + d0 e_G - n_G/c equals E - (n_H + u e_H)/c for Y = E + Delta."""
    G, H, u = sp.symbols("G H u", real=True)
    E = (x, sp.Integer(0))
    Dl = (
        -d0 * ev(G)[0] + (nv(G)[0] - nv(H)[0] - u * ev(H)[0]) / c,
        -d0 * ev(G)[1] + (nv(G)[1] - nv(H)[1] - u * ev(H)[1]) / c,
    )
    Y = (E[0] + Dl[0], E[1] + Dl[1])
    Yc = (Y[0] + d0 * ev(G)[0] - nv(G)[0] / c, Y[1] + d0 * ev(G)[1] - nv(G)[1] / c)
    return all(
        sp.simplify(Yc[i] - (E[i] - (nv(H)[i] + u * ev(H)[i]) / c)) == 0
        for i in range(2)
    )


def rows():
    E = (x, sp.Integer(0))
    return {
        "E,E,unit": zero(
            value([("pt", E), ("pt", E), ("arc", (E, sp.Integer(1)))], uu)
        ),
        "E,carc,K": row_carc(),
    }


def marks():
    G, H, u, k = sp.symbols("G H u k", positive=True)
    h = (1 - s * (y + dx)) / c - dy
    T, Tr = (sp.Integer(0), h), (dx, h + dy)
    E, Ep = (x, sp.Integer(0)), (-y, sp.Integer(0))
    e = sp.pi / 2 - t
    Dl = (
        -d0 * ev(G)[0] + (nv(G)[0] - nv(H)[0] - u * ev(H)[0]) / c,
        -d0 * ev(G)[1] + (nv(G)[1] - nv(H)[1] - u * ev(H)[1]) / c,
    )
    Y = (x + Dl[0], Dl[1])
    V = (Vx, Vy)
    eq2 = c * x + dot(V, nv(e)) - 1
    out = {}
    out["u=pi+t E',E',Tr"] = zero(
        value([("pt", Ep), ("pt", Ep), ("pt", Tr)], sp.pi + t)
    )
    out["u=pi/2+t E',E,V"] = zero(
        value([("pt", Ep), ("pt", E), ("pt", mir(V))], sp.pi / 2 + t) - eq2
    )
    kk = s / c
    xmy = kk / (1 + c) - dot(Dl, nv(e)) / c + dx + dy / kk
    out["u=0 Y,T,E'"] = zero(
        value([("pt", Y), ("pt", T), ("pt", Ep)], sp.Integer(0)).subs(x, y + xmy)
    )
    # c x + V.n_e = 1 from V - Em = n_F - w e_F, w = tan(a/2), F = e + a (a = asin z)
    F = e + a
    VV = (-x + nv(F)[0] - sp.tan(a / 2) * ev(F)[0], nv(F)[1] - sp.tan(a / 2) * ev(F)[1])
    out["c x + V.n_e = 1 from the V equations"] = cx0(c * x + dot(VV, nv(e)) - 1)
    return out


if __name__ == "__main__":
    res = {"Yc": yc_identity(), **rows(), **marks()}
    res["control 1/s radius rejected"] = not row_carc(radius=1 / s)
    res["control -u in K rejected"] = not row_carc(usign=-1)
    for kk_, vv in res.items():
        print(kk_, vv, flush=True)
    res["ALL"] = all(res.values())
    json.dump(res, open("bridge_escape_sym.json", "w"), indent=1)
    print("ALL", res["ALL"])
