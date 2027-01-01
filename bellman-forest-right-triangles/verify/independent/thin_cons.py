"""Claude: thin.md constructions S (reflections), D0, D1 (direct), point evaluation in mpmath.
Codex's scalar root equation is used ONLY to define x. Everything else is rebuilt from the geometric description:
tangency angles from support equalities with the stated derivative signs, straight pieces as e_v components (must be
positive), path length summed piece by piece and compared with the boxed E formula. Units of q (scaled)."""

from mpmath import atan, cos, fabs, findroot, mp, mpf, sin, sqrt

mp.dps = 40
nv = lambda v: (sin(v), cos(v))
ev = lambda v: (cos(v), -sin(v))
dot = lambda a, b: a[0] * b[0] + a[1] * b[1]
sub = lambda a, b: (a[0] - b[0], a[1] - b[1])
add = lambda a, b: (a[0] + b[0], a[1] + b[1])
mul = lambda m, a: (m * a[0], m * a[1])


def solve_sin(X, Y, r, dsign):
    """v in (0, pi/2) with X sin v + Y cos v = r and sign of d/dv (X cos v - Y sin v) as given."""
    out = []
    for z in (sqrt(X * X + Y * Y - r * r), -sqrt(X * X + Y * Y - r * r)):
        cv, sv = (r * Y + z * X) / (X * X + Y * Y), (r * X - z * Y) / (X * X + Y * Y)
        v = mp.atan2(sv, cv)
        if (X * cos(v) - Y * sin(v) > 0) == (dsign > 0):
            out.append(v)
    assert len(out) == 1, out
    return out[0]


def tangent_from_point(P, C, r, dsign):
    """angle v with P.n_v = C.n_v + r; dsign = sign of d/dv (P.n_v - C.n_v - r)."""
    X, Y = sub(P, C)
    return solve_sin(X, Y, r, dsign)


def switch(C1, r1, C2, r2):
    """angle with C1.n + r1 = C2.n + r2 and d/dv (second - first) > 0."""
    X, Y = sub(C2, C1)
    return solve_sin(X, Y, r1 - r2, +1)


def geometry(k, x, mode):
    t = atan(k)
    s, c = sin(t), cos(t)
    q = s * c
    y = x if mode == "S" else x - k / (1 + c)
    h = (1 - q * x) / c**2
    D = c * y + s * h
    T = (mpf(0), h)
    Er = (x, mpf(0))
    Ol = (y, mpf(0))  # right end, left end (outward coordinates)
    M = (-c * D, s * D)
    Np = (-y, -k * (x + y))
    U = (-x - k * h, k * x)
    L = (s * s * y - c * c * x, -q * (x + y))
    if mode == "S":
        right = [(M, mpf(1)), (L, mpf(1))]
        left = right
        endL = Er
    else:
        right = [(M, mpf(1)), (Np, 1 / c)]
        left = [(U, 1 / c), (L, mpf(1))] if mode == "D0" else [(L, mpf(1))]
        endL = Ol

    def half(circles, end):
        ang = [tangent_from_point(T, circles[0][0], circles[0][1], -1)]
        for (C1, r1), (C2, r2) in zip(circles, circles[1:]):
            ang.append(switch(C1, r1, C2, r2))
        X, Y = sub(end, circles[-1][0])
        ang.append(solve_sin(X, Y, circles[-1][1], +1))
        # straight pieces as e_v components; arcs radius * span
        pieces = []
        z = T
        for i, (C, r) in enumerate(circles):
            a0, a1 = ang[i], ang[i + 1]
            P0 = add(C, mul(r, nv(a0)))
            seg = sub(P0, z)
            assert fabs(dot(seg, nv(a0))) < mpf(10) ** -30, "not tangent"
            pieces.append(("seg", dot(seg, ev(a0))))
            pieces.append(("arc", r * (a1 - a0)))
            z = add(C, mul(r, nv(a1)))
        seg = sub(end, z)
        assert fabs(dot(seg, nv(ang[-1]))) < mpf(10) ** -30
        pieces.append(("seg", dot(seg, ev(ang[-1]))))
        return ang, pieces

    angR, pR = half(right, Er)
    angL, pL = half(left, endL)
    return dict(
        t=t,
        s=s,
        c=c,
        q=q,
        k=k,
        x=x,
        y=y,
        h=h,
        D=D,
        T=T,
        angR=angR,
        angL=angL,
        pR=pR,
        pL=pL,
        length=sum(v for _, v in pR) + sum(v for _, v in pL),
    )


def residual(k, x, mode):
    """Codex's root equation (used only to define x) and the boxed E (scaled, i.e. E/q)."""
    g = geometry(k, x, mode)
    t, s, c, q = g["t"], g["s"], g["c"], g["q"]
    S_, C_ = sin, cos
    if mode == "S":
        d, a, b = g["angR"]
        p = (S_(a) - c * (S_(a - t) - S_(d - t))) / c**2
        F = q * p + c * (C_(d - t) - C_(a - t)) + C_(a + 2 * t) - C_(b + 2 * t) - C_(b)
        return F, 2 * (p + b - d), g, dict(p=p)
    d, a, b = g["angR"]
    if mode == "D0":
        H, A, B = g["angL"]
    else:
        A, B = g["angL"]
        H = A
    R1 = (
        C_(b)
        - c * (C_(A + t) - C_(B + t))
        - (C_(H - t) - C_(A - t)) / c
        - k * (S_(b) - S_(a))
    )
    R2 = (
        C_(B)
        - s * (S_(B + t) - S_(A + t))
        - c * (C_(d - t) - C_(a - t))
        - (C_(a + t) - C_(b + t)) / c
    )
    Z = (
        S_(B)
        - s * (C_(A + t) - C_(B + t))
        - c * (S_(a - t) - S_(d - t))
        - (S_(b + t) - S_(a + t)) / c
    )
    p = R1 / q
    j = R2 / s
    Wr = (
        S_(b)
        + Z
        - c * (S_(B + t) - S_(A + t))
        - k * (C_(a) - C_(b))
        - (S_(A - t) - S_(H - t)) / c
    )
    F = c * c * p + c * j - Wr
    Esc = p + j + B - A + (A - H) / c + a - d + (b - a) / c
    return F, Esc, g, dict(p=p, j=j, Z=Z, H=H, A=A, B=B)


def solve(k, mode, x0=None):
    k = mpf(k)
    x = findroot(
        lambda xx: residual(k, xx, mode)[0], x0 if x0 is not None else mpf("0.53")
    )
    F, Esc, g, extra = residual(k, x, mode)
    return x, Esc, g, extra


if __name__ == "__main__":
    for mode, ks in (
        ("S", ["0.01", "0.1", "0.2", "0.278"]),
        ("D0", ["0.01", "0.05"]),
        ("D1", ["0.06", "0.15", "0.23321"]),
    ):
        for kk in ks:
            x, Esc, g, ex = solve(kk, mode)
            print(
                mode,
                kk,
                "x",
                mp.nstr(x, 15),
                "E/q",
                mp.nstr(Esc, 15),
                "length-E/q",
                mp.nstr(g["length"] - Esc, 3),
                "min piece",
                mp.nstr(min(v for _, v in g["pR"] + g["pL"]), 5),
                "E",
                mp.nstr(g["q"] * Esc, 15),
            )
