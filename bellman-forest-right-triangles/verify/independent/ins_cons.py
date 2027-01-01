"""Claude: RT4 insert.md modes 12.. rebuilt from the text (no Codex code imported; starting points by continuation from
my own mode 11 solution, mid4_cons). Scaled units (divide by q). Left half in local mirrored coordinates (left
endpoint (y, 0), the right endpoint E appears at Em = (-x, 0)), right half global.

Mode 12 (insert.md 'Equations for the answer', 'Path equations'), unknowns
  z, m, d0, xy, u, z2, J, rho, v2, cD = cos D, cP = cos P, cM = cos((r1 + r2)/2), sH = sin((r2 - r1)/2):
  left  T -> V = T + (m/s) e_A -> tangent at F (length u/s) -> arc 1/s about U3 on [F, r1] -> unit arc about Em on
        [r1, r2] -> arc 1/s about U2 on [r2, I] -> tangent at I (length v2/s) to (y, 0); U2 = U3 =
        Em - (1/s - 1)/cos((r2 - r1)/2) n_{(r1 + r2)/2} in mode 12;
  right T -> Tr = T + rho e_B0 -> tangent at D to K0 = B(U2) (= K1 = B(U3)) -> tangent at X (length u) to the unit
        arc about B(V) on [X, C] -> tangent at C to Y -> G to E;
  measures mu = s^-1 1[P, L] + s^-1 1[R, a0] + 1[X, C], xi = 1[r1, r2]; L = W - r2, R = W - r1, P = W - I,
  a0 = W - F, X = a0 + 2 atan u;
  equations: cos G = cJ + n_x, sj = cos I - c M1, Z = sin I - c M2, p + sJ + cj - Z + n_y = sin G; (3) of middle.md
  with X1 = C; |top| = 1; c x + V.n_e = 1; the tangencies; e_D - e_X = (e_P - e_L + e_R - e_a0)/s.
  Answer q(p + j + J + |mu| + |xi|)."""

from mpmath import acos, asin, atan, atan2, cos, findroot, mp, mpf, pi, sin, sqrt, tan

import mid4_cons as MC

mp.dps = 40
nv, ev, dot, sub, add, mul = MC.nv, MC.ev, MC.dot, MC.sub, MC.add, MC.mul
Ivec = MC.Ivec

NAMES = ("z", "m", "d0", "xy", "u", "z2", "J", "rho", "v2", "cD", "cP", "cM", "sH")
RANGES = {12: (".456416557", ".468592032")}


def system(k, vv, mode, info=False):
    k = mpf(k)
    t = atan(k)
    s, c = sin(t), cos(t)
    q = s * c
    e, W = pi / 2 - t, pi / 2 + t
    Phi = lambda P_: (s * P_[0] + c * P_[1], c * P_[0] - s * P_[1])
    dl = lambda w: 2 * atan(w)
    ap = lambda w: 2 * atan(s * sin(dl(w)) / (1 - s * cos(dl(w))))
    V_ = dict(zip(NAMES, vv))
    z, m, d0, xy, u, z2, J, rho, v2 = (V_[n] for n in NAMES[:9])
    D, P, Mid, Hh = acos(V_["cD"]), acos(V_["cP"]), acos(V_["cM"]), asin(V_["sH"])
    r1, r2 = Mid - Hh, Mid + Hh
    L, R = W - r2, W - r1
    I = W - P
    A = e - asin(z)
    a = W - A
    F = e + asin(z2)
    a0 = W - F
    X = a0 + dl(u)
    zb = 14 <= mode <= 17  # Z terms of mu and xi
    xb = mode <= 15  # X term of mu
    # angles of the right gaps (modes 13-18); Z2 = C from 17 makes cos G = cJ + n_x implicit in G
    u0 = None
    if mode == 12:
        Z1 = Z2 = None
    elif mode <= 14:
        u0 = tan((P - D) / 2)
        Z1 = L + dl(u0)
    else:
        Z1 = D

    def xi_of(Z2_):
        xis = [(r1, r2, mpf(1))]
        if zb:
            xis.append((W - Z2_, W - Z1, -s))
        nx_, ny_, m_ = mpf(0), mpf(0), mpf(0)
        for lo, hi, dens in xis:
            iv = Ivec(lo, hi, 0)
            nx_ += dens * iv[0]
            ny_ += dens * iv[1]
            m_ += dens * (hi - lo)
        return nx_, ny_, m_

    if mode >= 17:
        G = findroot(lambda g_: cos(g_) - c * J - xi_of(2 * e - g_)[0], acos(min(mpf("0.999"), c * J)))
        Z2 = 2 * e - G
    else:
        if mode == 13:
            Z2 = Z1
        elif mode >= 14:
            Z2 = R - dl(u)
        nx0 = xi_of(Z2)[0]
        G = acos(c * J + nx0)
    nx, ny, xi = xi_of(Z2)
    C = 2 * e - G
    v0 = sin(G - e)
    p = 2 * v0 / s
    top = (cos(A) + q * p, c * c * p - sin(A))
    B0 = atan2(top[1], top[0])
    dx, dy = mul(rho, ev(B0))
    xmy = k / (1 + c) - d0 * v0 / c + dx + dy / k
    x, y = (xy + xmy) / 2, (xy - xmy) / 2
    h = (1 - s * (y + dx)) / c - dy
    T = (mpf(0), h)
    Tr = (T[0] + dx, T[1] + dy)
    O = (-y, mpf(0))
    Em = (-x, mpf(0))
    By = (c * c * y, -q * y)
    Bc = lambda U: sub(mul(-s, Phi(U)), By)
    Bstar = Bc((-x, mpf(0)))
    Y = sub((x, mpf(0)), mul(d0, ev(G)))
    V = add(T, mul(m / s, ev(A)))
    BV = Bc(V)
    K = add(BV, nv(C))
    yE = (y, mpf(0))
    U2 = U3 = K0 = K1 = b1 = b2 = None
    if mode == 12:
        rU = (1 / s - 1) / cos(Hh)
        U2 = U3 = sub(Em, mul(rU, nv(Mid)))
        K0 = K1 = Bc(U2)
        b1 = b2 = (1 / s - 1) * tan(Hh)
    else:
        if mode <= 14:
            U2 = sub(yE, mul(1 / s, add(mul(v2, ev(I)), nv(I))))
            b2 = dot(sub(U2, Em), ev(r2))
            K0 = Bc(U2)
        else:
            K0 = add(Bstar, mul(1 - s, nv(D)))
        if mode <= 16:
            U3 = add(sub(V, mul(1 / s, nv(F))), mul((v2 if mode == 16 else u) / s, ev(F)))
            b1 = -dot(sub(U3, Em), ev(r1))
            K1 = Bc(U3)
        else:
            K1 = add(Bstar, mul(1 - s, nv(C)))
    # measure mu
    bands = [(P, L, 1 / s), (R, a0, 1 / s)]
    if zb:
        bands.append((Z1, Z2, mpf(1)))
    if xb:
        bands.append((X, C, mpf(1)))
    M1, M2, mu = mpf(0), mpf(0), mpf(0)
    for lo, hi, dens in bands:
        iv = Ivec(lo, hi, -t)
        M1 += dens * iv[0]
        M2 += dens * iv[1]
        mu += dens * (hi - lo)
    j = (cos(I) - c * M1) / s
    Z = sin(I) - c * M2
    f = [p + s * J + c * j - Z + ny - sin(G)]
    if mode <= 15:
        three = sub(sub(ev(A), ev(F)), add(mul(J, nv(e)), mul(s, sub(ev(W - C), ev(W - X)))))
        f += [three[0], three[1]]
    else:
        f += [z - z2, J - 2 * z]
    f.append(dot(top, top) - 1)
    f.append(c * x + dot(V, nv(e)) - 1)
    if mode == 12:
        f.append(dot(sub(V, U3), nv(F)) - 1 / s)
        f.append(dot(sub(U3, V), ev(F)) - u / s)
        f.append(dot(sub(yE, U2), nv(I)) - 1 / s)
        f.append(dot(sub(yE, U2), ev(I)) - v2 / s)
        f.append(dot(sub(K0, Tr), nv(D)))
        f.append(dot(sub(Y, K), nv(C)))
        chord = sub(sub(ev(D), ev(X)), mul(1 / s, add(sub(ev(P), ev(L)), sub(ev(R), ev(a0)))))
        f += [chord[0], chord[1]]
    else:
        # right: tangent at D from Tr to K0 (through 17); 18 goes from Tr straight to Y along e_C
        f.append(dot(sub(K0, Tr), nv(D)) if mode <= 17 else dot(sub(Y, Tr), nv(C)))
        # final right segment along e_C to Y: from K = B(V) + n_C (through 15), from K1 (16, 17); 18: D = C
        f.append(dot(sub(Y, K), nv(C)) if mode <= 15 else (dot(sub(Y, K1), nv(C)) if mode <= 17 else D - C))
        # left: 1/s arcs tangent to the unit arc about Em at r2 and r1, or the direct tangents (I = r2 from 15,
        # F = r1 from 17)
        f.append(dot(sub(U2, Em), nv(r2)) - (1 - 1 / s) if mode <= 14 else r2 - I)
        f.append(dot(sub(U3, Em), nv(r1)) - (1 - 1 / s) if mode <= 16 else r1 - F)
        if mode >= 15:
            f.append((x + y) * sin(I) - 1)
        if mode == 13:
            f.append(dot(sub(K1, K0), nv(Z1)))
            f.append((R - Z1) - dl(u))
        if mode <= 14:
            f.append((L - P) - ap(u0))
        if mode == 14:
            f.append(s * b2 - (1 - s) * u0)
        if 14 <= mode <= 16:
            f.append(s * b1 - (1 - s) * u)
        if mode <= 16:
            f.append((a0 - R) - ap(u))
        if mode == 15:
            f.append(v2 - s * (x + y) * cos(I))
        if mode == 16:
            f.append(X - C)
        if mode >= 17:
            f.append(dot(sub(V, Em), nv(F)) - 1)
            f.append(v2 - s * dot(sub(Em, V), ev(F)))
            f.append(u - tan((R - C) / 2))
    if not info:
        return f
    ans = p + j + J + mu + xi
    return dict(locals())


def guess12(k):
    """continuation from my mode 11 solution at k (it exists a little past the switch)."""
    S11, sol = MC.solve(k, 11)
    g = dict(zip(MC.NAMES[11], sol))
    x, y = S11["x"], S11["y"]
    Em = (-x, mpf(0))
    d = sub(S11["U2"], Em)
    Mid = atan2(-d[0], -d[1])  # n_Mid = -(U2 - Em)/|U2 - Em|
    return [g[n] for n in NAMES[:9]] + [
        cos(S11["D"]),
        cos(S11["P"]),
        cos(Mid),
        mpf("1e-6"),
    ]


def solve(k, mode=12, g=None):
    g = g or guess12(k)
    sol = findroot(
        lambda *v: system(k, list(v), mode), g, tol=mpf(10) ** -32, maxsteps=300
    )
    sol = [sol[i] for i in range(len(g))]
    return system(k, sol, mode, True), sol


if __name__ == "__main__":
    import sys

    for kv in sys.argv[1:] or [".4565", ".46", ".465", ".4685"]:
        Sx, sol = solve(kv)
        print(
            kv,
            "ans",
            mp.nstr(Sx["ans"], 20),
            "r2-r1",
            mp.nstr(Sx["r2"] - Sx["r1"], 8),
            "max|f|",
            mp.nstr(max(abs(v) for v in Sx["f"]), 3),
            flush=True,
        )


RANGES.update({13: (".468592033", ".468981974"), 14: (".468981975", ".473964466"), 15: (".473964467", ".485237014"),
               16: (".485237015", ".487251767"), 17: (".487251768", ".507226518"), 18: (".507226519", ".5100242")})


def build(g):
    """both halves as pieces (left local, right global); returns (left, right, bad)."""
    tol = mpf(10) ** -25
    mode, s = g["mode"], g["s"]
    left, right, bad = [], [], []

    def seg(lst, P0, P1, ang, tag):
        d = sub(P1, P0)
        if abs(dot(d, nv(ang))) > tol:
            bad.append(("dir", tag, mp.nstr(dot(d, nv(ang)), 5)))
        ln = dot(d, ev(ang))
        if ln < -tol:
            bad.append(("neg", tag, mp.nstr(ln, 5)))
        lst.append(("seg", P0, P1, ln, tag))

    def arc(lst, Cn, r, a0_, a1_, tag):
        if a1_ - a0_ < -tol:
            bad.append(("arc<0", tag, mp.nstr(a1_ - a0_, 5)))
        lst.append(("arc", Cn, r, a0_, a1_, r * (a1_ - a0_), tag))

    T, Tr, V, Em, yE, xE = g["T"], g["Tr"], g["V"], g["Em"], g["yE"], (g["x"], mpf(0))
    A, F, I, r1, r2, D, C, G = (g[n] for n in ("A", "F", "I", "r1", "r2", "D", "C", "G"))
    U2, U3 = g["U2"], g["U3"]
    # left (local)
    seg(left, T, V, A, "T-V")
    if mode <= 16:
        seg(left, V, add(U3, mul(1 / s, nv(F))), F, "V-U3")
        arc(left, U3, 1 / s, F, r1, "U3arc")
        seg(left, add(U3, mul(1 / s, nv(r1))), add(Em, nv(r1)), r1, "b1")
    else:
        seg(left, V, add(Em, nv(F)), F, "V-unit")
    arc(left, Em, mpf(1), r1, r2, "unit")
    if mode <= 14:
        seg(left, add(Em, nv(r2)), add(U2, mul(1 / s, nv(r2))), r2, "b2")
        arc(left, U2, 1 / s, r2, I, "U2arc")
        seg(left, add(U2, mul(1 / s, nv(I))), yE, I, "U2-end")
    else:
        seg(left, add(Em, nv(I)), yE, I, "unit-end")
    # right (global)
    seg(right, T, Tr, g["B0"], "top")
    if mode == 18:
        seg(right, Tr, g["Y"], C, "Tr-Y")
    else:
        K0, K1, Bs = g["K0"], g["K1"], g["Bstar"]
        seg(right, Tr, K0, D, "Tr-K0")
        if mode == 13:
            seg(right, K0, K1, g["Z1"], "K0-K1")
        elif mode >= 14:
            Z1, Z2 = g["Z1"], g["Z2"]
            seg(right, K0, add(Bs, mul(1 - s, nv(Z1))), Z1, "K0-B*")
            arc(right, Bs, 1 - s, Z1, Z2, "B*arc")
            seg(right, add(Bs, mul(1 - s, nv(Z2))), K1, Z2, "B*-K1")
        if mode <= 15:
            BV, X = g["BV"], g["X"]
            seg(right, K1, add(BV, nv(X)), X, "K1-BV")
            arc(right, BV, mpf(1), X, C, "BVarc")
            seg(right, g["K"], g["Y"], C, "K-Y")
        else:
            seg(right, K1, g["Y"], C, "K1-Y")
    seg(right, g["Y"], xE, G, "Y-end")
    return left, right, bad


def checks(g):
    """stated identities and angle orders (escape section)."""
    mode, s, t, e, W = g["mode"], g["s"], g["t"], g["e"], g["W"]
    tol = mpf(10) ** -25
    out = []
    close = lambda P_, Q_: max(abs(v) for v in sub(P_, Q_)) < tol
    Bs = g["Bstar"]
    if mode <= 14 and g["b2"] is not None:
        out.append(("K0 = B* + (1-s) n_L + s b2 e_L", close(g["K0"], add(add(Bs, mul(1 - s, nv(g["L"]))), mul(s * g["b2"], ev(g["L"]))))))
    if mode <= 16:
        out.append(("K1 = B* + (1-s) n_R - s b1 e_R", close(g["K1"], sub(add(Bs, mul(1 - s, nv(g["R"]))), mul(s * g["b1"], ev(g["R"]))))))
    if mode <= 15:
        out.append(("K1 = B(V) + n_a0 + u e_a0", close(g["K1"], add(add(g["BV"], nv(g["a0"])), mul(g["u"], ev(g["a0"]))))))
    # orders: top in (0, t); right D..C and left A in (t, e); F..I and G in (e, pi/2)
    out.append(("0 < B0 < t", 0 < g["B0"] < t))
    rt = [g["D"]] + ([g["Z1"], g["Z2"]] if mode >= 13 else []) + ([g["X"]] if mode <= 15 else []) + [g["C"]]
    out.append(("t < D <= .. <= C < e", t < rt[0] and rt[-1] < e and all(rt[i] <= rt[i + 1] + tol for i in range(len(rt) - 1))))
    out.append(("t < A < e", t < g["A"] < e))
    lt = [g["F"], g["r1"], g["r2"], g["I"]]
    out.append(("e < F <= r1 <= r2 <= I < pi/2", e < lt[0] and lt[-1] < pi / 2 and all(lt[i] <= lt[i + 1] + tol for i in range(3))))
    out.append(("e < G < pi/2", e < g["G"] < pi / 2))
    return out


def length(left, right, s):
    return sum(p_[3] if p_[0] == "seg" else p_[5] for p_ in left + right)


CHAIN = {}


def solve_mode(k, mode):
    """root of mode at k by continuation along the chain of switches (cached starting points)."""
    import ins_join as J

    k = mpf(k)
    if mode not in CHAIN:
        prev = None
        Sx, prev = solve(mpf(J.BR[13]) - mpf("1e-4"), 12)
        kk = mpf(J.BR[13]) - mpf("1e-4")
        CHAIN[12] = (kk, prev)
        for i in range(13, mode + 1):
            b = mpf(J.BR[i])
            for kk_ in [kk + (b - kk) * f for f in (mpf("0.5"), mpf("0.9"), 1)]:
                So, prev = solve(kk_, i - 1, prev)
            g = list(prev)
            if i == 16:
                g[8] = g[4]
            if i == 17:
                g[4] = mpf("1e-12")
            So, prev = solve(b + mpf("1e-9"), i, g)
            kk = b + mpf("1e-9")
            CHAIN[i] = (kk, prev)
    kk, prev = CHAIN[mode]
    if mode in LAST and abs(k - LAST[mode][0]) < abs(k - kk):
        kk, prev = LAST[mode]  # warm start from the last root of this mode
    n = max(1, int(abs(k - kk) / mpf("0.002")) + 1)
    for f in range(1, n + 1):
        Sx, prev = solve(kk + (k - kk) * f / n, mode, prev)
    LAST[mode] = (k, prev)
    return Sx, prev


LAST = {}
