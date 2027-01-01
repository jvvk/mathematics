"""Claude: middle.md constructions, modes 0-7 (reflections allowed; path symmetric, right half built), mpmath points.
The text's equations (J, K, (1), the g equations, the mode 5-7 equations) are used ONLY to fix the unknowns.
Everything else is rebuilt from the geometric description: tangency and switch angles from support equalities with
the stated derivative signs, straight pieces as e_v components (must be positive), corners turning clockwise, angle
orders, and the half-path length summed piece by piece, compared with the boxed E (scaled units: E_scaled = E/q).
Conventions of thin.md: n_v = (sin v, cos v), e_v = (cos v, -sin v); right half from T (top) to E = (x, 0)."""

from mpmath import asin, atan, cos, findroot, mp, mpf, pi, sin, sqrt

from thin_cons import add, dot, ev, mul, nv, solve_sin, sub

mp.dps = 40
TOL = mpf(10) ** -25

RANGES = {
    0: ("0.278", "0.27827582"),
    1: ("0.27827584", "0.28625582"),
    2: ("0.28625584", "0.34719008"),
    3: ("0.3471901", "0.35274"),
    4: ("0.38026", "0.404206922"),
    5: ("0.404206924", "0.406680922"),
    6: ("0.406680924", "0.46789912"),
    7: ("0.46789914", "0.46821319"),
}
START = {
    0: [0.123],
    1: [0.124, 0.03],
    2: [0.15],
    3: [0.2, 0.13],
    4: [0.22, 0.29, 0.14],
    5: [0.134, 0.134],
    6: [0.09, 0.61],
    7: [0.017],
}  # floating starting guesses only


def trig(k):
    t = atan(k)
    return t, sin(t), cos(t), sin(t) * cos(t)


# ---------------------------------------------------------------- modes 0-4
def defs04(k, v, m):
    """the text's definitions: x, n, F, h, T, M, L, and the e/b/g angles from u (and c_g in mode 4)."""
    t, s, c, q = trig(k)
    u = v[0]
    w = sqrt(1 - u * u)
    e = pi / 2 - t
    b = e - asin(u)
    g = mp.acos(v[2]) if m == 4 else e + asin(u)
    if m == 0:
        n = mpf(0)
        x = 1 / (2 * c * w)
    elif m == 1:
        n = v[1]
        x = (1 - 2 * n * u * w) / (2 * c * w)
    elif m == 2:
        n = u / (w * (1 + w))
        x = (1 - n * u) / (2 * c)
    else:
        n = v[1]
        x = (1 + n * cos(g + t)) / (2 * c)
    E = (x, mpf(0))
    F = sub(E, mul(n, ev(g)))
    X, H = F
    h = (1 - s * (c * X + s * H)) / c**2
    T = (mpf(0), h)
    if m == 4:
        D = c * x + s * H
        M = (-c * D - s * s * X, s * D - q * X)
    else:
        D = c * x + s * h
        M = (-c * D, s * D)
    L = (s * s * x - c * c * x, -2 * q * x)
    return dict(
        t=t,
        s=s,
        c=c,
        q=q,
        k=k,
        u=u,
        w=w,
        e=e,
        b=b,
        g=g,
        n=n,
        x=x,
        E=E,
        F=F,
        X=X,
        H=H,
        h=h,
        T=T,
        M=M,
        L=L,
    )


def angles04(G, m):
    """d: tangent from T to M (negative derivative); a: switch M -> L (modes 0-2), a = b (3, 4)."""
    d = solve_sin(*sub(G["T"], G["M"]), mpf(1), -1)
    if m <= 2:
        X, Y = sub(G["L"], G["M"])
        a = solve_sin(X, Y, mpf(0), +1)
    else:
        a = G["b"]
    return d, a


def pj04(G, d, a, m):
    t, s, c, q, b = G["t"], G["s"], G["c"], G["q"], G["b"]
    io = 1 if m == 4 else 0
    U = cos(d - t) - cos(a - t)
    V = sin(a - t) - sin(d - t)
    Y = c * U + cos(a + 2 * t) - cos(b + 2 * t)
    p = (sin(a) - c * V + io * s * U) / c**2
    J = (cos(b) - q * p - Y - io * s * V) / (2 * c)
    return p, J, U, V


def eqs04(k, v, m):
    G = defs04(k, v, m)
    d, a = angles04(G, m)
    p, J, U, V = pj04(G, d, a, m)
    s, c, u = G["s"], G["c"], G["u"]
    C = G["L"] if m <= 2 else G["M"]
    one = dot(sub(G["F"], C), nv(G["b"])) - 1  # (1)
    K = 2 * u - s * p
    if m == 0:
        return [J]
    if m == 1:
        return [J, J - K]
    if m == 2:
        return [J - K]
    if m == 3:
        return [J - K, one]
    return [one, cos(G["g"]) - c * J - c * U, sin(G["g"]) - p - s * J - c * V]


def build04(k, v, m):
    G = defs04(k, v, m)
    d, a = angles04(G, m)
    p, J, U, V = pj04(G, d, a, m)
    t, s, c, b, e, g = G["t"], G["s"], G["c"], G["b"], G["e"], G["g"]
    circles = [(G["M"], d, a)] + ([(G["L"], a, b)] if m <= 2 else [])
    C_last = circles[-1][0]
    # b rebuilt geometrically: tangent from F to the last circle, positive derivative (the path leaves the circle)
    b_geo = solve_sin(*sub(G["F"], C_last), mpf(1), +1)
    pieces, z = [], G["T"]
    for i, (C, a0, a1) in enumerate(circles):
        P0 = add(C, nv(a0))
        seg = sub(P0, z)
        assert abs(dot(seg, nv(a0))) < TOL, ("not tangent", m, i)
        pieces.append(("seg", dot(seg, ev(a0))))
        pieces.append(("arc", a1 - a0))
        z = add(C, nv(a1))
    seg = sub(G["F"], z)
    assert abs(dot(seg, nv(b))) < TOL, ("F not on the tangent at b", m)
    pieces.append(("seg", dot(seg, ev(b))))
    fe = sub(G["E"], G["F"])
    pieces.append(("seg", dot(fe, ev(g))))
    assert abs(dot(fe, nv(g))) < TOL
    half = sum(val for _, val in pieces)
    checks = dict(
        b_geo=abs(b_geo - b) < TOL,
        order=bool(t < d <= a + TOL and a <= b + TOL and b < e < g < pi / 2),
        pieces=all(val > -TOL for kind, val in pieces),
        strict=all(
            val > 0
            for kind, val in (pieces[:-1] if m == 0 else pieces)
            if kind == "seg"
        ),
    )
    E_box = 2 * (p + J + b - d)
    return dict(
        G=G,
        d=d,
        a=a,
        b=b,
        p=p,
        J=J,
        U=U,
        V=V,
        pieces=pieces,
        length=2 * half,
        E_box=E_box,
        checks=checks,
    )


# ---------------------------------------------------------------- modes 6, 7 (and 5's lower arc)
def defs67(k, cb, cd, m):
    t, s, c, q = trig(k)
    sb = sqrt(1 - cb * cb)
    if m == 7:
        cd = c * c - s * s  # d = 2t
    sd = sqrt(1 - cd * cd)
    p = sd / c**2
    ca = (cd - q * p) / 2
    sa = sqrt(1 - ca * ca)
    J = (cb - k * (sb - sa)) / c
    n = cb / (c * (1 + sb))
    H = c * c * (k / c - n)
    D = 1 / c - k * H
    l = (k * D - ca / c) / sa
    X = (sa / c - l * ca - k * H) / 2
    x = D - X
    r = (1 - 2 * q * X - H) / (c * c * sd - q * cd)
    z = X - r * cd
    h = H + r * sd
    a, b, d = mp.acos(ca), mp.acos(cb), mp.acos(cd)
    return dict(
        t=t,
        s=s,
        c=c,
        q=q,
        k=k,
        ca=ca,
        sa=sa,
        cb=cb,
        sb=sb,
        cd=cd,
        sd=sd,
        a=a,
        b=b,
        d=d,
        p=p,
        J=J,
        n=n,
        H=H,
        D=D,
        l=l,
        X=X,
        x=x,
        r=r,
        z=z,
        h=h,
    )


def eqs67(k, v, m):
    G = defs67(k, v[0], v[1] if m == 6 else None, m)
    f = [G["p"] + G["s"] * G["J"] + G["k"] * (G["ca"] - G["cb"]) - G["sb"]]
    if m == 6:
        f.append(G["z"])
    return f


def lower_arc(G, F, E):
    """from F: tangent to the arc centred (-X - kH, H - kD), radius 1/c, normals [a, b]; final tangent to E."""
    c = G["c"]
    X, H = F
    Cq = (-X - G["k"] * H, H - G["k"] * G["D"])
    a_geo = solve_sin(
        *sub(F, Cq), 1 / c, -1
    )  # path arrives at the arc: support difference decreasing
    b_geo = solve_sin(*sub(E, Cq), 1 / c, +1)
    Pa = add(Cq, mul(1 / c, nv(G["a"])))
    Pb = add(Cq, mul(1 / c, nv(G["b"])))
    s1, s2 = sub(Pa, F), sub(E, Pb)
    assert abs(dot(s1, nv(G["a"]))) < TOL and abs(dot(s2, nv(G["b"]))) < TOL, (
        "lower arc tangency"
    )
    return Cq, a_geo, b_geo, dot(s1, ev(G["a"])), dot(s2, ev(G["b"]))


def build67(k, v, m):
    G = defs67(k, v[0], v[1] if m == 6 else None, m)
    s, c, t = G["s"], G["c"], G["t"]
    corner = (G["z"], G["h"])
    F = (G["X"], G["H"])
    E = (G["x"], mpf(0))
    tr = sub(F, corner)
    assert abs(dot(tr, nv(G["d"]))) < TOL, "F not on e_d from the corner"
    Cq, a_geo, b_geo, l_geo, n_geo = lower_arc(G, F, E)
    pieces = [
        ("top", G["z"]),
        ("seg", dot(tr, ev(G["d"]))),
        ("seg", l_geo),
        ("arc", (G["b"] - G["a"]) / c),
        ("seg", n_geo),
    ]
    half = sum(val for _, val in pieces)
    checks = dict(
        a_geo=abs(a_geo - G["a"]) < TOL,
        b_geo=abs(b_geo - G["b"]) < TOL,
        l=abs(l_geo - G["l"]) < TOL,
        n=abs(n_geo - G["n"]) < TOL,
        r=abs(pieces[1][1] - G["r"]) < TOL,
        order=bool(0 < G["d"] < G["a"] < G["b"] < pi / 2 and pi / 2 - t < G["a"]),
        pieces=all(val > -TOL for _, val in pieces),
        z=bool(G["z"] > 0) if m == 7 else abs(G["z"]) < TOL,
    )
    E_box = 2 * (G["p"] + G["J"] + (G["b"] - G["a"]) / c)
    return dict(G=G, pieces=pieces, length=2 * half, E_box=E_box, checks=checks)


# ---------------------------------------------------------------- mode 5
def defs5(k, v):
    ca, cb = v
    t, s, c, q = trig(k)
    sa, sb = sqrt(1 - ca * ca), sqrt(1 - cb * cb)
    n = cb / (c * (1 + sb))
    H = c * c * (k / c - n)
    D = 1 / c - k * H
    l = (k * D - ca / c) / sa
    X = (sa / c - l * ca - k * H) / 2
    x = D - X
    h = (1 - s * (c * X + s * H)) / c**2
    K = c * x + s * H
    M = (-c * K - s * s * X, s * K - q * X)
    T, F, E = (mpf(0), h), (X, H), (x, mpf(0))
    d = solve_sin(*sub(T, M), mpf(1), -1)
    j = solve_sin(*sub(F, M), mpf(1), +1)
    U = cos(d - t) - cos(j - t)
    V = sin(j - t) - sin(d - t)
    p = (sin(j) - c * V + s * U) / c**2
    J = (cb - k * (sb - sa) - c * U) / c
    return dict(
        t=t,
        s=s,
        c=c,
        q=q,
        k=k,
        ca=ca,
        sa=sa,
        cb=cb,
        sb=sb,
        a=mp.acos(ca),
        b=mp.acos(cb),
        n=n,
        H=H,
        D=D,
        l=l,
        X=X,
        x=x,
        h=h,
        M=M,
        T=T,
        F=F,
        E=E,
        d=d,
        j=j,
        U=U,
        V=V,
        p=p,
        J=J,
    )


def eqs5(k, v):
    G = defs5(k, v)
    s, c, q, k_ = G["s"], G["c"], G["q"], G["k"]
    return [
        G["p"] + s * G["J"] + k_ * (G["ca"] - G["cb"]) + c * G["V"] - G["sb"],
        q * G["p"] + 2 * G["ca"] + s * G["V"] - cos(G["j"]) - c * G["U"],
    ]


def build5(k, v):
    G = defs5(k, v)
    c, t = G["c"], G["t"]
    M, T, F, E = G["M"], G["T"], G["F"], G["E"]
    P0, P1 = add(M, nv(G["d"])), add(M, nv(G["j"]))
    s0, s1 = sub(P0, T), sub(F, P1)
    assert abs(dot(s0, nv(G["d"]))) < TOL and abs(dot(s1, nv(G["j"]))) < TOL
    Cq, a_geo, b_geo, l_geo, n_geo = lower_arc(G, F, E)
    pieces = [
        ("seg", dot(s0, ev(G["d"]))),
        ("arc", G["j"] - G["d"]),
        ("seg", dot(s1, ev(G["j"]))),
        ("seg", l_geo),
        ("arc", (G["b"] - G["a"]) / c),
        ("seg", n_geo),
    ]
    half = sum(val for _, val in pieces)
    checks = dict(
        a_geo=abs(a_geo - G["a"]) < TOL,
        b_geo=abs(b_geo - G["b"]) < TOL,
        l=abs(l_geo - G["l"]) < TOL,
        n=abs(n_geo - G["n"]) < TOL,
        order=bool(t < G["d"] < G["j"] < G["a"] < G["b"] < pi / 2),
        pieces=all(val > 0 for _, val in pieces),
    )
    E_box = 2 * (G["p"] + G["J"] + G["j"] - G["d"] + (G["b"] - G["a"]) / c)
    return dict(G=G, pieces=pieces, length=2 * half, E_box=E_box, checks=checks)


# ---------------------------------------------------------------- driver
def equations(k, v, m):
    if m <= 4:
        return eqs04(k, v, m)
    if m == 5:
        return eqs5(k, v)
    return eqs67(k, v, m)


def build(k, v, m):
    k = mpf(k)
    if m <= 4:
        return build04(k, v, m)
    if m == 5:
        return build5(k, v)
    return build67(k, v, m)


SEED = {2: lambda P: [P[1][0]], 3: lambda P: [P[2][0], mpf('0.13')]}  # continuity from the previous mode


def solve(k, m, v0=None):
    k = mpf(k)
    v0 = [mpf(z) for z in (v0 or START[m])]
    if len(v0) == 1:
        return [findroot(lambda u: equations(k, [u], m)[0], (v0[0], v0[0] * mpf("1.0001")), tol=mpf(10) ** -32, maxsteps=200)]
    sol = findroot(lambda *v: equations(k, list(v), m), v0, tol=mpf(10) ** -32, maxsteps=200)
    return [sol[i] for i in range(len(v0))]


if __name__ == "__main__":
    prev = {}
    for m, (lo, hi) in RANGES.items():
        for kk in (lo, str((mpf(lo) + mpf(hi)) / 2), hi):
            v = solve(kk, m, prev.get(m) or SEED.get(m, lambda P: None)(prev))
            prev[m] = v
            B = build(kk, v, m)
            print(
                m,
                mp.nstr(mpf(kk), 10),
                [mp.nstr(z, 10) for z in v],
                "len-Ebox %.1e" % float(B["length"] - B["E_box"]),
                "E_scaled",
                mp.nstr(B["E_box"], 12),
                "E",
                mp.nstr(B["E_box"] * trig(mpf(kk))[3], 12),
                {kc: vv for kc, vv in B["checks"].items() if vv is not True},
            )
