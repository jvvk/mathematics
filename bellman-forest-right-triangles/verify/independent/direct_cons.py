"""Claude: RT4 direct.md modes -1..5 rebuilt from the text (no Codex code imported).
Solves the stated equations in mpmath, builds both halves piece by piece (tangent points, arcs), checks every
tangency, every piece length positive and the angle orders, and compares the summed path length with the boxed
answer q[p + j + J + mu + nu + B - A] and with the report's enclosures. Scaled units (divide by q)."""

from mpmath import acos, asin, atan, atan2, cos, findroot, mp, mpf, pi, sin, sqrt

mp.dps = 40
nv = lambda v: (sin(v), cos(v))
ev = lambda v: (cos(v), -sin(v))
dot = lambda a, b: a[0] * b[0] + a[1] * b[1]
sub = lambda a, b: (a[0] - b[0], a[1] - b[1])
add = lambda *a: (sum(x[0] for x in a), sum(x[1] for x in a))
mul = lambda m, a: (m * a[0], m * a[1])
nrm = lambda a: sqrt(dot(a, a))

RANGES = {
    -1: (".23321", ".2332126"),
    0: (".2332126", ".2477968"),
    1: (".2477968", ".2985671"),
    2: (".2985671", ".3245519"),
    3: (".3245519", ".3422306"),
    4: (".3422306", ".3433567"),
    5: (".3433567", ".34695"),
}


def proj_angle(X, Y, r):
    """both roots v in (-pi, pi] of X sin v + Y cos v = r, with the sign of the derivative X cos v - Y sin v."""
    R2 = X * X + Y * Y
    out = []
    for zz in (sqrt(R2 - r * r), -sqrt(R2 - r * r)):
        cv, sv = (r * Y + zz * X) / R2, (r * X - zz * Y) / R2
        v = atan2(sv, cv)
        out.append((v, X * cos(v) - Y * sin(v)))
    return out


def pos_root(P, C, r):
    """the angle with (P - C).n_v = r and positive derivative of the left side (direct.md root rule)."""
    X, Y = sub(P, C)
    roots = [v for v, dv in proj_angle(X, Y, r) if dv > 0]
    assert len(roots) == 1
    return roots[0]


def system(k, vv, mode, info=False):
    k = mpf(k)
    t = atan(k)
    s, c = sin(t), cos(t)
    q = s * c
    e, W = pi / 2 - t, pi / 2 + t
    z, uu, third = vv[0], vv[1], vv[2]
    w = sqrt(1 - z * z)
    B = e - asin(z)
    if mode < 2:
        F, d, J, xpy = B, mpf(0), mpf(0), 1 / (c * w)
    else:
        F, J = 2 * e - B, 2 * z
        d = vv[6] if mode == 5 else z / (w * (1 + w))
        xpy = (1 - d * z) / c
    if mode >= 3:
        v0, d0 = vv[3], vv[4]
        R = e - asin(v0)
        G = 2 * e - R
    else:
        v0 = d0 = mpf(0)
    xmy = k / (1 + c) - d0 * v0 / c
    x, y = (xpy + xmy) / 2, (xpy - xmy) / 2
    h = (1 - s * y) / c
    T = (mpf(0), h)
    L = (s * s * y - c * c * x, -q * (x + y))
    D0 = c * y + s * h
    M = (-c * D0, s * D0)
    Q = (-y, -k * (x + y))
    V = sub((y, mpf(0)), mul(d, ev(F)))
    if mode == -1:
        u = mpf(0)
        a = acos(third)
        H = A = acos(uu)  # independent angle, H = A
    else:
        u = uu
        a = acos(third)
    delta = 2 * atan(u)
    b = a + 2 * atan(s * sin(delta) / (1 - s * cos(delta)))
    D, C = a - delta, b + delta
    if mode != -1:
        H, A = W - b, W - a
    m = vv[5] if mode >= 4 else u
    K = add(M, nv(b), mul(m, ev(b)))
    U = add(T, mul(m / s, ev(H)), mul(-1 / s, nv(H)))
    f = [dot(sub(K, T), nv(D)), dot(sub(U, L), nv(A)) + 1 / s - 1]
    if mode == 5:
        f[1] = dot(sub(V, U), nv(A)) - 1 / s
        f.append(A - B)
    Y = None
    if mode <= 0:
        R = pos_root(Q, M, 1 - 1 / c)  # (Q-M).n_R = 1 - 1/c
        G = pos_root((x, mpf(0)), Q, 1 / c)
        Y = (x, mpf(0))
    elif mode <= 2:
        Y = (x, mpf(0))
        R = pos_root(Y, M, mpf(1))
        G = R
    else:
        Y = sub((x, mpf(0)), mul(d0, ev(G)))
        if mode == 3:
            f.append(dot(sub(Y, M), nv(R)) - 1)
        else:
            f.append(dot(sub(Y, K), nv(C)))
            # R = C
            f.append(R - C)
    I = lambda a0, a1, off: (
        cos(a0 + off) - cos(a1 + off),
        sin(a1 + off) - sin(a0 + off),
    )  # int n_{v+off}
    l1, l2 = I(A, B, t)
    mA, mB = I(a, b, -t), I(C, R, -t)
    m1, m2 = mA[0] / s + mB[0], mA[1] / s + mB[1]
    if mode <= 0:
        t1, t2 = I(R, G, t)
        n1, n2 = I(R, G, 0)
    else:
        t1 = t2 = n1 = n2 = mpf(0)
    if mode >= 3:
        p = 2 * v0 / s
        f.append(cos(G) - c * J - c * l1)
    else:
        p = (cos(G) - c * J - c * l1 - k * n2) / q
    j = (cos(F) - s * l2 - c * m1 - t1 / c) / s
    Z = sin(F) - s * l1 - c * m2 - t2 / c
    f.append(
        p
        + s * J
        + c * j
        - Z
        - (sin(G) + (s * s * p if mode < 3 else 0) - c * l2 - k * n1)
    )
    if not info:
        return f
    mu = (b - a) / s + (R - C)
    nu = (G - R) / c if mode <= 0 else mpf(0)
    ans = p + j + J + mu + nu + B - A
    return dict(locals())


GUESS = {
    -1: [0.0837, 0.47, 0.7526],
    0: [0.05, None, 0.75],
    3: [0.05, None, 0.75, 0.2, 0.03],
    4: [0.05, None, 0.75, 0.214, 0.05, 0.08],
    5: [0.05, None, 0.75, 0.214, 0.05, 0.08, 0.031],
}


def solve(k, mode, guess=None):
    g = guess or GUESS.get(mode, GUESS[0])
    g = [mpf(x) if x is not None else mpf(k) - mpf(".233") for x in g]
    sol = findroot(
        lambda *v: system(k, list(v), mode), g, tol=mpf(10) ** -32, maxsteps=200
    )
    sol = [sol[i] for i in range(len(g))]
    return system(k, sol, mode, True), sol


def build(S):
    """both halves as piece lists; returns (left pieces, right pieces, checks)."""
    g = S
    tol = mpf(10) ** -25
    T, mode = g["T"], g["mode"]
    left, right, bad = [], [], []

    def seg(lst, P0, P1, ang, tag):
        dl = sub(P1, P0)
        if abs(dot(dl, nv(ang))) > tol:
            bad.append(("dir", tag, dot(dl, nv(ang))))
        ln = dot(dl, ev(ang))
        if ln < -tol:
            bad.append(("neg", tag, ln))
        lst.append(("seg", P0, P1, ln))

    def arc(lst, Cn, r, a0, a1, tag):
        if a1 - a0 < -tol:
            bad.append(("arc<0", tag, a1 - a0))
        lst.append(("arc", Cn, r, a0, a1, r * (a1 - a0)))

    # left
    s, c = g["s"], g["c"]
    H, A, B, F, U, L, V = g["H"], g["A"], g["B"], g["F"], g["U"], g["L"], g["V"]
    yE = (g["y"], mpf(0))
    if mode == -1:
        seg(left, T, add(L, nv(A)), A, "T-L")
    else:
        seg(left, T, add(U, mul(1 / s, nv(H))), H, "T-U")
        arc(left, U, 1 / s, H, A, "Uarc")
        if mode == 5:
            seg(left, add(U, mul(1 / s, nv(A))), V, A, "U-V")
        else:
            seg(left, add(U, mul(1 / s, nv(A))), add(L, nv(A)), A, "U-L")
    if mode != 5:
        arc(left, L, mpf(1), A, B, "Larc")
        seg(left, add(L, nv(B)), V, B, "L-V")
    if g["d"] > 0:
        seg(left, V, yE, F, "V-end")
    # right
    K, M, Q, Y = g["K"], g["M"], g["Q"], g["Y"]
    D, C, R, G = g["D"], g["C"], g["R"], g["G"]
    xE = (g["x"], mpf(0))
    seg(right, T, K, D, "T-K")
    if mode >= 4:
        seg(right, K, Y, C, "K-Y")
    else:
        seg(right, K, add(M, nv(C)), C, "K-M")
        arc(right, M, mpf(1), C, R, "Marc")
        if mode <= 0:
            seg(right, add(M, nv(R)), add(Q, mul(1 / c, nv(R))), R, "M-Q")
            arc(right, Q, 1 / c, R, G, "Qarc")
            seg(right, add(Q, mul(1 / c, nv(G))), Y, G, "Q-Y")
        else:
            seg(right, add(M, nv(R)), Y, R, "M-Y")
    if g["d0"] > 0:
        seg(right, Y, xE, G, "Y-end")
    return left, right, bad


def length(pcs):
    return sum(p[-1] for p in pcs)


REPORT = {
    ".24": (".481136795228290", ".481136795326266"),
    ".31": (".599177281886252", ".599177282009316"),
}


def mode_of(k):
    k = mpf(k)
    for md, (a0, a1) in RANGES.items():
        if mpf(a0) <= k <= mpf(a1):
            return md
    return None


if __name__ == "__main__":
    import sys

    ks = sys.argv[1:] or [
        ".23321",
        ".2332126",
        ".24",
        ".26",
        ".28",
        ".29",
        ".31",
        ".32",
        ".33",
        ".34",
        ".343",
        ".344",
        ".346",
        ".34695",
    ]
    for kk in ks:
        md = mode_of(kk)
        S, sol = solve(kk, md)
        lp, rp, bad = build(S)
        Lsc = length(lp) + length(rp)
        q = S["q"]
        line = (
            f"k={kk} mode={md} ans={mp.nstr(q * S['ans'], 16)} path={mp.nstr(q * Lsc, 16)} "
            f"diff={mp.nstr(Lsc - S['ans'], 3)} res={mp.nstr(max(abs(x) for x in system(kk, sol, md)), 3)} "
            f"bad={bad}"
        )
        if kk in REPORT:
            lo, hi = map(mpf, REPORT[kk])
            line += f" in_report={lo <= q * S['ans'] <= hi}"
        print(line)
