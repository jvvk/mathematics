"""Claude: RT4 middle.md modes 6..11 rebuilt from the text (no Codex code imported; Codex's starting guesses only).
Solves the stated equations in mpmath, builds both halves piece by piece (left in local mirrored coordinates, right
global), checks every tangency and every piece length, the angle orders of the escape section, the two stated
equivalences (K = M + n_b + m e_b, K0 = -s Phi U2 - B_y), and compares the summed path length with the boxed answer
q(p + j + J + mu(R)). Scaled units (divide by q)."""

from mpmath import acos, asin, atan, atan2, cos, findroot, mp, mpf, pi, sin, sqrt, tan

import direct_cons as DC

mp.dps = 40
nv, ev, dot, sub, add, mul = DC.nv, DC.ev, DC.dot, DC.sub, DC.add, DC.mul

RANGES = {
    6: (".3469502", ".3567654"),
    7: (".3567654", ".3653307"),
    8: (".3653307", ".4195069"),
    9: (".4195069", ".4250244"),
    10: (".4250244", ".4439978"),
    11: (".4439978", ".4564164"),
}
NAMES = {
    6: ("z", "u1", "ca", "v0", "d0", "m", "dd"),
    7: ("z", "m", "d0", "xy", "l"),
    8: ("z", "m", "d0", "xy", "u", "z2", "J", "l"),
    9: ("z", "m", "d0", "xy", "u", "z2", "J"),
    10: ("z", "m", "d0", "xy", "u", "z2", "J", "rho"),
    11: ("z", "m", "d0", "xy", "u", "z2", "J", "rho", "v2"),
}


def Ivec(a0, a1, off):
    """int_{a0}^{a1} n_{v + off} dv."""
    return (cos(a0 + off) - cos(a1 + off), sin(a1 + off) - sin(a0 + off))


def root_neg(P, C, r):
    """the angle v with (P - C).n_v = r and (P - C).e_v < 0."""
    X, Y = sub(P, C)
    roots = [v for v, dv in DC.proj_angle(X, Y, r) if dv < 0]
    assert len(roots) == 1
    return roots[0]


def half_angle(Dp, u, s):
    """relation (1): from a' and u: (D', a', b', C') with a' - D' = C' - b' = 2 atan u."""
    dl = 2 * atan(u)
    return dl, 2 * atan(s * sin(dl) / (1 - s * cos(dl)))


def system(k, vv, mode, info=False):
    k = mpf(k)
    t = atan(k)
    s, c = sin(t), cos(t)
    q = s * c
    e, W = pi / 2 - t, pi / 2 + t
    Phi = lambda P: (s * P[0] + c * P[1], c * P[0] - s * P[1])
    V_ = dict(zip(NAMES[mode], vv))
    z = V_["z"]
    w = sqrt(1 - z * z)
    A = e - asin(z)
    a = W - A
    f = []
    if mode == 6:
        # variables as in direct.md mode 5 (u = u1); A = B, R = C, cos G = cJ are equations there
        u1, m, d0, v0, dd = V_["u1"], V_["m"], V_["d0"], V_["v0"], V_["dd"]
        a = acos(V_["ca"])
        A = W - a
        B = e - asin(z)
        z2, J = z, 2 * z
        F = e + asin(z2)
        R = e - asin(v0)
        G = 2 * e - R
        dl1, ba = half_angle(None, u1, s)
        b = a + ba
        C = b + dl1
        X1 = a - dl1
        D = X = X1
        H = W - b
        I = F
        d = dd
        xy = (1 - d * z) / c
        rho = mpf(0)
        f += [A - B, R - C, cos(G) - c * J]
    else:
        m, d0, xy = V_["m"], V_["d0"], V_["xy"]
        z2 = z if mode == 7 else V_["z2"]
        J = 2 * z if mode == 7 else V_["J"]
        F = e + asin(z2)
        G = acos(c * J)
        C = 2 * e - G
        v0 = sin(G - e)
        if mode <= 8:
            u1 = (1 - s) * tan((C - a) / 2) / (1 + s)
            dl1 = 2 * atan(u1)
            X1 = a - dl1
            b = C - dl1
            H = W - b
        else:
            u1, dl1, X1, b, H = mpf(0), mpf(0), C, a, A
        a0 = W - F
        if mode == 7:
            u = tan((X1 - a0) / 2)
        else:
            u = V_["u"]
        dl, ap = half_angle(None, u, s)
        X = a0 + dl
        P = a0 - ap
        D = P - dl
        I = W - P
        rho = V_.get("rho", mpf(0))
        v2 = V_.get("v2", u)
    p = 2 * v0 / s
    # top segment (modes 10, 11)
    if mode >= 10:
        top = (cos(A) + q * p, c * c * p - sin(A))
        B0 = atan2(top[1], top[0])
        dx, dy = mul(rho, ev(B0))
    else:
        top, B0, dx, dy = None, None, mpf(0), mpf(0)
    xmy = k / (1 + c) - d0 * v0 / c + dx + dy / k
    x, y = (xy + xmy) / 2, (xy - xmy) / 2
    h = (1 - s * (y + dx)) / c - dy
    T = (mpf(0), h)
    Tr = (T[0] + dx, T[1] + dy)
    O = (-y, mpf(0))
    By = (c * c * y, -q * y)
    D0 = c * y + s * h
    M = (-c * D0, s * D0)
    Y = sub((x, mpf(0)), mul(d0, ev(G)))
    if mode == 6:
        U = add(T, mul(m / s, ev(H)), mul(-1 / s, nv(H)))
        V = sub((y, mpf(0)), mul(d, ev(F)))
        K = sub(mul(-s, Phi(U)), By)
        f += [
            dot(sub(K, O), nv(D)) - 1,
            dot(sub(V, U), nv(A)) - 1 / s,
            dot(sub(Y, K), nv(C)),
        ]
        l = dot(sub(V, U), ev(A))
        U2 = K0 = BV = None
        l2 = mpf(0)
    else:
        if mode <= 8:
            U = add(T, mul(m / s, ev(H)), mul(-1 / s, nv(H)))
            l = V_["l"] if mode in (7, 8) else None
            V = add(U, mul(1 / s, nv(A)), mul(l, ev(A)))
            K = sub(mul(-s, Phi(U)), By)
        else:
            U, l = None, mpf(0)
            V = add(T, mul(m / s, ev(A)))
            K = add(sub(mul(-s, Phi(V)), By), nv(C))
        U2 = sub((y, mpf(0)), mul(1 / s, add(mul(v2, ev(I)), nv(I))))
        l2 = dot(sub(U2, V), ev(F))
        K0 = sub(mul(-s, Phi(U2)), By)
        BV = sub(mul(-s, Phi(V)), By)
        f += [dot(sub(Y, K), nv(C)), dot(sub(V, U2), nv(F)) - 1 / s]
        if mode == 7:
            f += [dot(sub(K, K0), nv(X)), c * x + dot(V, nv(e)) - 1]
        else:
            three = sub(
                sub(ev(A), ev(F)),
                add(mul(J, nv(e)), mul(s, sub(ev(W - X1), ev(W - X)))),
            )
            if mode == 8:
                f += [s * l - u1]
            else:
                f += [c * x + dot(V, nv(e)) - 1]
            f += [s * l2 - u, three[0], three[1]]
            if mode == 8:
                f += [c * x + dot(V, nv(e)) - 1]
            if mode >= 10:
                f += [dot(top, top) - 1]
            if mode >= 11:
                f += [dot(sub(K0, Tr), nv(D))]
    # right start angle S
    S = D if mode == 11 else root_neg(Tr, O, mpf(1))
    # measure and the remaining equations
    I12 = Ivec(S, D, -t)
    Mv = list(I12)
    mu = D - S
    if mode == 6:
        bands = [(a, b, 1 / s)]
    else:
        bands = [(X, X1, mpf(1)), (P, a0, 1 / s), (a, b, 1 / s)]
    for lo, hi, dens in bands:
        iv = Ivec(lo, hi, -t)
        Mv[0] += dens * iv[0]
        Mv[1] += dens * iv[1]
        mu += dens * (hi - lo)
    j = (cos(I) - c * Mv[0] - s * I12[1]) / s
    Z = sin(I) - c * Mv[1] + s * I12[0]
    f.insert(0, p + s * J + c * j - Z - sin(G))
    if not info:
        return f
    ans = p + j + J + mu
    return dict(locals())


GUESS = {
    7: [0.065, 0.13, 0.135, None, 0.15],
    8: [0.07, 0.14, 0.15, 1.055, 0.018, 0.065, 0.132, 0.15],
    9: [0.124, 0.33, 0.29, 1.062, 0.014, 0.107, 0.152],
    10: [0.105, 0.309, 0.314, 1.059, 0.021, 0.111, 0.168, 0.058],
    11: [0.1, 0.29, 0.32, 1.05, 0.025, 0.11, 0.18, 0.09, 0.03],
}


def guess(k, mode):
    k = mpf(k)
    if mode == 6:
        S, sol = DC.solve("0.34695", 5)
        return list(sol)
    g = list(GUESS[mode])
    if g[3] is None:
        g[3] = sqrt(1 + k * k) - mpf("0.01")
    return [mpf(x) for x in g]


def solve(k, mode, g=None):
    g = g or guess(k, mode)
    sol = findroot(
        lambda *v: system(k, list(v), mode), g, tol=mpf(10) ** -32, maxsteps=300
    )
    sol = [sol[i] for i in range(len(g))]
    return system(k, sol, mode, True), sol


def build(S):
    """both halves as piece lists (left local, right global); returns (left, right, bad)."""
    g = S
    tol = mpf(10) ** -25
    mode = g["mode"]
    left, right, bad = [], [], []

    def seg(lst, P0, P1, ang, tag):
        dl = sub(P1, P0)
        if abs(dot(dl, nv(ang))) > tol:
            bad.append(("dir", tag, mp.nstr(dot(dl, nv(ang)), 5)))
        ln = dot(dl, ev(ang))
        if ln < -tol:
            bad.append(("neg", tag, mp.nstr(ln, 5)))
        lst.append(("seg", P0, P1, ln, tag))

    def arc(lst, Cn, r, a0, a1, tag):
        if a1 - a0 < -tol:
            bad.append(("arc<0", tag, mp.nstr(a1 - a0, 5)))
        lst.append(("arc", Cn, r, a0, a1, r * (a1 - a0), tag))

    s = g["s"]
    T, Tr, O, V = g["T"], g["Tr"], g["O"], g["V"]
    H, A, F, I, D, S_, C, G = (
        g["H"],
        g["A"],
        g["F"],
        g["I"],
        g["D"],
        g["S"],
        g["C"],
        g["G"],
    )
    yE, xE = (g["y"], mpf(0)), (g["x"], mpf(0))
    # left (local)
    if mode <= 8:
        U = g["U"]
        seg(left, T, add(U, mul(1 / s, nv(H))), H, "T-U")
        arc(left, U, 1 / s, H, A, "Uarc")
        seg(left, add(U, mul(1 / s, nv(A))), V, A, "U-V")
    else:
        seg(left, T, V, A, "T-V")
    if mode == 6:
        seg(left, V, yE, F, "V-end")
    else:
        U2 = g["U2"]
        seg(left, V, add(U2, mul(1 / s, nv(F))), F, "V-U2")
        arc(left, U2, 1 / s, F, I, "U2arc")
        seg(left, add(U2, mul(1 / s, nv(I))), yE, I, "U2-end")
    # right (global)
    if mode >= 10:
        seg(right, T, Tr, g["B0"], "top")
    K = g["K"]
    if mode == 11:
        seg(right, Tr, g["K0"], D, "Tr-K0")
    else:
        seg(right, Tr, add(O, nv(S_)), S_, "Tr-O")
        arc(right, O, mpf(1), S_, D, "Oarc")
        seg(
            right,
            add(O, nv(D)),
            K if mode == 6 else g["K0"],
            D,
            "O-K" if mode == 6 else "O-K0",
        )
    if mode == 7:
        seg(right, g["K0"], K, g["X"], "K0-K")
    elif mode >= 8:
        BV, X, X1 = g["BV"], g["X"], g["X1"]
        seg(right, g["K0"], add(BV, nv(X)), X, "K0-BV")
        arc(right, BV, mpf(1), X, X1, "BVarc")
        if mode == 8:
            seg(right, add(BV, nv(X1)), K, X1, "BV-K")
        else:
            gap = sub(add(BV, nv(X1)), K)
            if max(abs(gap[0]), abs(gap[1])) > tol:
                bad.append(("BV end != K", mp.nstr(gap[0], 5), mp.nstr(gap[1], 5)))
    seg(right, K, g["Y"], C, "K-Y")
    seg(right, g["Y"], xE, G, "Y-end")
    return left, right, bad


def checks(g):
    """stated equivalences, orders and named lengths (escape section)."""
    mode, s, t, e, W = g["mode"], g["s"], g["t"], g["e"], g["W"]
    out = []
    tol = mpf(10) ** -25
    Km = add(g["M"], nv(g["b"]), mul(g["m"], ev(g["b"])))
    if mode <= 8:
        out.append(("K = M + n_b + m e_b", max(abs(x) for x in sub(Km, g["K"])) < tol))
    if mode >= 7:
        K0b = add(g["O"], nv(g["P"]), mul(-g["v2"], ev(g["P"])))
        out.append(
            ("K0 = O + n_P - v2 e_P", max(abs(x) for x in sub(K0b, g["K0"])) < tol)
        )
        K0c = add(g["O"], nv(g["D"]), mul(g["u"], ev(g["D"])))
        if mode <= 10:
            out.append(
                ("K0 = O + n_D + u e_D", max(abs(x) for x in sub(K0c, g["K0"])) < tol)
            )
        if mode >= 8:
            K0d = add(g["BV"], nv(g["a0"]), mul(s * g["l2"], ev(g["a0"])))
            out.append(
                (
                    "K0 = B_V + n_a0 + s l2 e_a0",
                    max(abs(x) for x in sub(K0d, g["K0"])) < tol,
                )
            )
        if mode == 8:
            Kd = add(g["BV"], nv(g["a"]), mul(-s * g["l"], ev(g["a"])))
            out.append(
                ("K = B_V + n_a - s l e_a", max(abs(x) for x in sub(Kd, g["K"])) < tol)
            )
    if mode in (6, 7):
        three = sub(
            sub(ev(g["A"]), ev(g["F"])),
            add(mul(g["J"], nv(e)), mul(s, sub(ev(W - g["X1"]), ev(W - g["X"])))),
        )
        out.append(("(3) automatic", max(abs(x) for x in three) < tol))
    if mode == 6:
        out.append(("x+y by (2)", abs(g["c"] * g["x"] + dot(g["V"], nv(e)) - 1) < tol))
    # orders: t < S <= D <= X <= X1 <= C < e < G < pi/2, t < H <= A < e < F <= I < pi/2
    seq = [
        ("t", t),
        ("S", g["S"]),
        ("D", g["D"]),
        ("X", g["X"]),
        ("X1", g["X1"]),
        ("C", g["C"]),
        ("e", e),
        ("G", g["G"]),
        ("pi/2", pi / 2),
    ]
    seq2 = [
        ("t", t),
        ("H", g["H"]),
        ("A", g["A"]),
        ("e", e),
        ("F", g["F"]),
        ("I", g["I"]),
        ("pi/2", pi / 2),
    ]
    for sq in (seq, seq2):
        for (n0, v0_), (n1, v1_) in zip(sq, sq[1:]):
            out.append((f"{n0}<={n1}", v0_ <= v1_ + tol))
    if mode >= 10:
        out.append(("0<B0<t", 0 < g["B0"] < t))
    if mode == 6:
        out.append(("D+F<=W", g["D"] + g["F"] <= W + tol))
    out.append(("T-O.e_S<0", mode == 11 or dot(sub(g["Tr"], g["O"]), ev(g["S"])) < 0))
    return out


def length(pcs):
    return sum(p[3] if p[0] == "seg" else p[5] for p in pcs)


def mode_of(k):
    k = mpf(k)
    for md, (a0, a1) in RANGES.items():
        if mpf(a0) <= k <= mpf(a1):
            return md
    return None


if __name__ == "__main__":
    import sys

    ks = sys.argv[1:] or [
        ".347",
        ".35",
        ".355",
        ".3567",
        ".358",
        ".36",
        ".365",
        ".37",
        ".38",
        ".39",
        ".40",
        ".41",
        ".419",
        ".42",
        ".425",
        ".43",
        ".44",
        ".4439",
        ".445",
        ".45",
        ".456",
    ]
    for kk in ks:
        md = mode_of(kk)
        S, sol = solve(kk, md)
        lp, rp, bad = build(S)
        Lsc = length(lp) + length(rp)
        ck = [n for n, ok in checks(S) if not ok]
        print(
            f"k={kk} mode={md} ans={mp.nstr(S['q'] * S['ans'], 16)} diff={mp.nstr(Lsc - S['ans'], 3)} "
            f"res={mp.nstr(max(abs(x) for x in system(kk, sol, md)), 3)} bad={bad} failed={ck}",
            flush=True,
        )
