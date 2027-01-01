"""Certified independent recheck (Claude) of the RH3 analytic parts (REPORT s.2, s.3 path conditions, s.6, s.7, s.9).

Own code from route-r3-RH3/REPORT.md; nothing from route-r3-RH3 or route-r2-RH2 is imported. Arb at 150 bits.
Units: radians inside, degrees in tables (D = pi/180). A = a/D.

Units of work (each saved to progress_<stem>.json when it finishes):
  pcells   6.68..8.05 deg in .0005 cells: certified root p of P_t = 0 (unique within .01 deg of the s.2 predictor),
           |p - pred| < .002; P_tt > 0; path conditions of s.3 (X < J_x < 2X, 0 < J_y < Y, p > 3a, b > p + 2a);
           d/da B(a, p(a)) > 0 (a0 unique); target c*(A) <= 1/P(p) (bands 0-3);
           bands 1-3: s.6 lower-line test (polygon conditions of s.5 and positive curvature on |t - p| <= r D);
           band 0: arc root (v, d0, w) by Krawczyk (unique within .01 deg per coordinate), P_a > F_a (a1 unique),
           arc path conditions (a > 8.025), y > x + 2a (a < 8.027), and the full s.6 switch test (three pieces,
           concave join, asymmetric delta with feasibility).
  fcells   5.9..6.683 deg in .0001 cells: certified root f of B = 0 (unique within .019 deg of c), predictor error
           bounds of s.8, target c*_band <= 1/P(f), d/da P_t(a, f(a)) > 0 (R0 >= 0 below a0);
           6.4..6.683: s.7 first-range local tests; 5.9..6.4: the extension tests (bands 6-11), on the P(f) branch
           for A > 5.9623 and on the W branch (v = p_W, h0 = h(p_W)) for A < 5.9624;
           5.9..6: root p_W of W_t = 0 (unique within .01 deg of its predictor), d/da W_t(a, f(a)) > 0,
           W_tt > 0 and h' > 0 between f and p_W, path conditions at f and p_W.
  points   switch brackets a-, a0, a1 and the quoted values of s.9.
Usage: rh3_analytic.py [run|status|<unit>]
"""

from __future__ import annotations

import json
import sys
import time
from fractions import Fraction
from pathlib import Path

from flint import arb, arb_series, ctx

ctx.prec = 150
PI = arb.pi()
D = PI / 180
HERE = Path(__file__).resolve().parent
PROGRESS = HERE / f"progress_{Path(__file__).stem}.json"
N3 = 3


class Fail(AssertionError):
    pass


def need(cond: bool, *info: object) -> None:
    if not cond:
        raise Fail(" ".join(str(i) for i in info))


def S(x, k=1):
    """Jet x + k eps, truncated after eps^2."""
    return arb_series([x, k], prec=N3)


def hull(lo: arb, hi: arb) -> arb:
    return lo.union(hi)


def pieces(lo: arb, hi: arb, n: int):
    for i in range(n):
        yield hull(lo + (hi - lo) * i / n, lo + (hi - lo) * (i + 1) / n)


def sq(u):
    return u * u


def ball(r: arb) -> arb:
    return hull(-r, r)


def A_(s: str) -> arb:
    return arb(s)


# ---------------------------------------------------------------- geometry (s.2, s.5)
def top(a, t):
    b = PI / 2 - a / 2
    q = ((b - t - a) / 2).tan()
    return b, b.cos() + q * b.sin(), b.sin() - q * b.cos()


def jpt(a, t, h=0):
    c = ((a + h) / 2).cos()
    g = t - (a + h) / 2
    return g.cos() / c, g.sin() / c


def Pf(a, t, h=0):
    _, X, Y = top(a, t)
    H, K = jpt(a, t, h)
    return (sq(2 * X - H) + sq(K)).sqrt() + (sq(H - X) + sq(Y - K)).sqrt()


def Bf(a, t):
    _, X, _ = top(a, t)
    return 2 * X * (t - 2 * a).cos() - 1


def hgap(a, t):
    _, X, _ = top(a, t)
    return t - 2 * a - (1 / (2 * X)).acos()


def Wf(a, t):
    return Pf(a, t, hgap(a, t))


def links(a, t, h=0):
    """x, y with n_x along J_h - Q and n_y along T - J_h (first quadrant)."""
    _, X, Y = top(a, t)
    H, K = jpt(a, t, h)
    return ((2 * X - H) / K).atan(), ((H - X) / (Y - K)).atan()


def TR(a, t, x, y, w):
    _, X, Y = top(a, t)
    return X * (w.sin() + x.sin() - y.sin()) + Y * (w.cos() - x.cos() + y.cos())


def GP(a, t, x, y, w, z):
    hm = (t + z) / 2
    return TR(a, t, x, y, w) + ((hm - x).sin() + (y - hm).sin()) / ((t - z) / 2).cos()


def GA(a, t, x, y, w):
    e = t - a - x
    d = y - t
    return TR(a, t, x, y, w) + y - x + 2 * (e.sin() - e + d.sin() - d)


def F3(a, t, d, x):
    return GA(a, t, x, t + d, x)


def Cth(a, t, tp, th):
    """d/dtheta of Cf."""
    _, X, Y = top(a, t)
    _, U, V = top(a, tp)
    return (X + U) * th.sin() - (Y - V) * th.cos()


def Cf(a, t, tp, th):
    _, X, Y = top(a, t)
    _, U, V = top(a, tp)
    return 1 - (X + U) * th.cos() - (Y - V) * th.sin()


def mk(a, t, x, y, w):
    """Numerators of m and k (denominator sin(b - u) > 0) for the atoms at u = t + a and b."""
    b = PI / 2 - a / 2
    u = t + a
    Rx = w.sin() + x.sin() - y.sin()
    Ry = w.cos() - x.cos() + y.cos()
    return Rx * b.sin() - Ry * b.cos(), Ry * u.cos() - Rx * u.sin()


def feasible(a, t, x, y, w, arc, tag, gap=None):
    """gap: y - x computed without interval correlation loss (defaults to y - x)."""
    gap = y - x if gap is None else gap
    b = PI / 2 - a / 2
    z, u = t - a, t + a
    need(0 < x < z < t < y < u < b, tag, "order")
    mn, kn = mk(a, t, x, y, w)
    need(
        mn > 0 and mn < 2 * (u - y).sin() * (b - u).sin() and kn > 0, tag, "m,k", mn, kn
    )
    need(w.sin() + x.sin() < 1, tag, "sin sum")
    need(sq(w.sin() + x.sin()) + sq(w.cos() - x.cos()) < 1, tag, "total norm")
    if arc:
        need(2 * t - y < A_("25.5") * D, tag, "arc density end")
    else:
        need(
            (t - y).cos() > (t - x).cos() and (z - x).cos() > (z - y).cos(),
            tag,
            "A_z,A_t",
        )
        if gap is not False:
            need(gap >= 2 * a, tag, "y-x>=2j")


# ---------------------------------------------------------------- derivative helpers
def d1(f, a, t):
    return f(a, S(t))[1]


def d2(f, a, t):
    return 2 * f(a, S(t))[2]


def mixed(f, a, t):
    return f(S(a), S(t))[2] - f(S(a), t)[2] - f(a, S(t))[2]


def da(f, a, t):
    return f(S(a), t)[1]


def P_t(a, t):
    return d1(Pf, a, t)


def W_t(a, t):
    return d1(Wf, a, t)


# ---------------------------------------------------------------- predictors and targets (degrees)
def pred_p(A):
    Z = A - 8
    return A_("28.7191053") + Z * (
        A_("-1.02378252") + Z * (A_(".03216515") - Z * A_(".00176386"))
    )


def pred_c(A):
    return A_("30.13966") - A_(".14") * (A - A_("6.6"))


def pred_w(A):
    return A_("30.219296") - A_(".647") * (A - A_("5.96"))


def pred_arc(A):
    Z = A - 8
    return (
        A_("28.613298") + Z * (A_("-.921309") + Z * A_(".09855")),
        A_("6.46159") + Z * (A_(".670466") - Z * A_(".0147")),
        A_("19.014432") + Z * (A_(".360918") - Z * A_(".04535")),
    )


C0S = {
    4: ".89668645",
    5: ".89668637",
    6: ".8966862",
    7: ".8966860",
    8: ".8966859",
    9: ".8966855",
    10: ".8966860",
    11: ".8966857",
}


def target(band: int, A):
    if band <= 3:
        Z = A - 8
        return A_(".90037260") + Z * (
            A_(".002714533") + Z * (A_(".0000542415") - Z * A_(".000003569"))
        )
    u = A - A_("6.6")
    return A_(C0S[band]) + u * (
        A_(".002588622") + u * (A_("-.000218518") + A_(".000015095") * u)
    )


def target_slope(band: int, A):
    return target(band, S(A))[1]


def fband(A: arb) -> int:
    for band, lo in [
        (4, "6.54"),
        (5, "6.4"),
        (6, "6.3"),
        (7, "6.2"),
        (8, "6.1"),
        (9, "6"),
        (10, "5.96"),
        (11, "5.9"),
    ]:
        if A.mid() >= arb(lo):
            return band
    raise Fail("band")


# ---------------------------------------------------------------- scalar interval Newton
def newton(g, gp, gmid_centred, box, m, iters=6):
    """g: root function; gp(box) derivative over box; gmid_centred(m) enclosure of g(a, m) for all a in the cell."""
    first = True
    for _ in range(iters):
        der = gp(box)
        need(not der.contains(0), "newton derivative sign")
        N = m - gmid_centred(m) / der
        if first:
            need(
                box.lower() < N.lower() and N.upper() < box.upper(),
                "newton not inside",
                N,
                box,
            )
            first = False
        N = N.intersection(box)
        box = N
        m = arb(N.mid())
    return box


def cell(lo_deg: arb, hi_deg: arb):
    A = hull(lo_deg, hi_deg)
    return A * D, arb(A.mid()) * D, A


def root_p(a, am, A):
    box = pred_p(A) * D + ball(A_(".01") * D)
    m = arb(pred_p(arb(A.mid())).mid()) * D
    return newton(
        None,
        lambda T: d2(Pf, a, T),
        lambda t: P_t(am, t) + mixed(Pf, a, t) * (a - am),
        box,
        m,
    )


def root_f(a, am, A):
    box = pred_c(A) * D + ball(A_(".019") * D)
    m = arb(pred_c(arb(A.mid())).mid()) * D
    return newton(
        None,
        lambda T: d1(Bf, a, T),
        lambda t: Bf(am, t) + da(Bf, a, t) * (a - am),
        box,
        m,
    )


def root_w(a, am, A):
    box = pred_w(A) * D + ball(A_(".01") * D)
    m = arb(pred_w(arb(A.mid())).mid()) * D
    return newton(
        None,
        lambda T: d2(Wf, a, T),
        lambda t: W_t(am, t) + mixed(Wf, a, t) * (a - am),
        box,
        m,
    )


# ---------------------------------------------------------------- 3D Krawczyk for the arc point
def grad3(a, p):
    t, d, x = p
    return [F3(a, S(t), d, x)[1], F3(a, t, S(d), x)[1], F3(a, t, d, S(x))[1]]


def hess3(a, p):
    t, d, x = p

    def dir2(k):
        args = [S(v, k[i]) if k[i] else v for i, v in enumerate((t, d, x))]
        return F3(a, *args)[2]

    e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    diag = [dir2(k) for k in e]
    H = [[None] * 3 for _ in range(3)]
    for i in range(3):
        H[i][i] = 2 * diag[i]
    for i in range(3):
        for j in range(i + 1, 3):
            k = tuple(1 if r in (i, j) else 0 for r in range(3))
            H[i][j] = H[j][i] = dir2(k) - diag[i] - diag[j]
    return H


def inv3(M):
    import numpy as np

    return np.linalg.inv(
        np.array([[float(M[i][j].mid()) for j in range(3)] for i in range(3)])
    )


def root_arc(a, am, A):
    pr = pred_arc(A)
    box = [v * D + ball(A_(".01") * D) for v in pr]
    prm = pred_arc(arb(A.mid()))
    m = [arb(v.mid()) * D for v in prm]
    first = True
    for _ in range(5):
        Hm = hess3(am, m)
        Hinv = inv3(Hm)
        Hv = [[arb(float(Hinv[i][j])) for j in range(3)] for i in range(3)]
        g = grad3(a, m)  # a-ball: encloses G(a, m) for all a in the cell
        J = hess3(a, box)
        K = []
        norm = arb(0)
        for i in range(3):
            row = m[i] - sum((Hv[i][k] * g[k] for k in range(3)), arb(0))
            rs = arb(0)
            for j in range(3):
                Mij = (1 if i == j else 0) - sum(
                    (Hv[i][k] * J[k][j] for k in range(3)), arb(0)
                )
                row += Mij * (box[j] - m[j])
                rs += abs(Mij)
            norm = norm.max(rs) if i else rs
            K.append(row)
        if first:
            need(norm < 1, "krawczyk contraction", norm)
            for i in range(3):
                need(
                    box[i].lower() < K[i].lower() and K[i].upper() < box[i].upper(),
                    "krawczyk inside",
                    i,
                )
            first = False
        box = [K[i].intersection(box[i]) for i in range(3)]
        m = [arb(v.mid()) for v in box]
    return box


# ---------------------------------------------------------------- s.3 path conditions at a polygon contact
def path_ok(a, t, h=0, tag=""):
    b, X, Y = top(a, t)
    H, K = jpt(a, t, h)
    need(X < H < 2 * X and Y > K > 0, tag, "J between Q and T")
    need(t > 3 * a + h and b > t + 2 * a, tag, "gap separation")


# ---------------------------------------------------------------- s.6
def lower_line(a, p, r_deg: str, A):
    x, y0 = links(a, p)
    s = A_(".44") if A.mid() > arb("7.9") else A_(".8")
    r = A_(r_deg) * D
    for h in pieces(-r, r, 6):
        t = p + h
        y = y0 + s * h
        feasible(a, t, x, y, x, False, "lower")
        g = GP(a, S(t), x, S(y, s), x, S(t) - a)[2]
        need(g > 0, "lower convex", A, h / D)


def upper_switch(a, p, arcp, A):
    X0, Y0 = links(a, p)
    v, d0, w = arcp
    l = w + 2 * a - d0
    rr = p + (X0 + 2 * a - Y0) / A_(".8")
    R = A_(".483") * D
    need(p - R < l < rr < p + R, "split order", A)
    need(p - R < v < p + R, "v in range")
    # convexity of both end lines over the whole contact range
    for j in pieces(p - R, p + R, 10):
        need(GA(a, S(j), w, S(j + d0), w)[2] > 0, "arc line convex", A)
        need(
            GP(a, S(j), X0, S(Y0 + A_(".8") * (j - p), A_(".8")), X0, S(j) - a)[2] > 0,
            "poly line convex",
            A,
        )
    # negative definite Hessian of GA(j, x, x + 2a, x) on the join rectangle
    J = hull(l, rr)
    Xr = hull(X0, w)

    def sec(h, k):
        xx = S(Xr, k) if k else Xr
        return GA(a, S(J, h) if h else J, xx, xx + 2 * a, xx)[2]

    f, g = sec(1, 0), sec(0, 1)
    hm = sec(1, 1) - f - g
    need(f < 0 and 4 * f * g > hm * hm, "join concave", A)
    # asymmetry
    sl = A_(".6")
    for mode in range(3):
        lo, hi = [(p - R, l), (l, rr), (rr, p + R)][mode]
        for j in pieces(lo, hi, 10):
            if mode == 0:
                x, y = w, j + d0
            elif mode == 1:
                x = w + (X0 - w) * (j - l) / (rr - l)
                y = x + 2 * a
            else:
                x, y = X0, Y0 + A_(".8") * (j - p)
            for dl in pieces(-R, R, 10):
                t1, x1, y1, w1 = j + dl, x + sl * dl, y + sl * dl, x - sl * dl
                arc = mode != 2
                # mode 0: y - x = j + d0 - w <= l + d0 - w = 2a since j <= l (pieces of [p - R, l])
                feasible(a, t1, x1, y1, w1, arc, f"asym{mode}", gap=False)  # y - x >= 2a: j >= rr, by definition of rr
                if arc:
                    g = GA(a, S(t1), S(x1, sl), S(y1, sl), S(w1, -sl))[2]
                else:
                    g = GP(a, S(t1), S(x1, sl), S(y1, sl), S(w1, -sl), S(t1) - a)[2]
                need(g > 0, "asym convex", A, mode)


# ---------------------------------------------------------------- s.7
def local7(a, v, h0, dpos, A, spec):
    """spec: dict r_lo, r_hi (deg offsets), H (deg), beta, sigma, mode in {'first', 'band68', 'band9', 'band1011'}."""
    b = PI / 2 - a / 2
    x, y0 = links(a, v, h0)
    lo, hi = spec["lo"] * D, spec["hi"] * D
    Hc = spec["H"] * D
    beta, sigma = spec["beta"], spec["sigma"]
    th0 = v - 2 * a - h0
    K = Cf(a, S(v), S(v), S(th0))[1]
    need(K > 0, "K > 0", A)
    need(dpos > 0 or spec["mode"] == "first", "numerator", A)
    R0 = dpos.max(arb(0)) / K
    if sigma != 0:  # R0 = max(d, 0)/K >= 0 by definition
        need(R0 > sigma * Hc, "weights nonneg", A)
    Rmax = R0 + sigma * h0
    Rmin = R0 + sigma * (h0 - Hc)
    T = v + hull(lo, hi)
    theta = T - 2 * a - hull(arb(0), Hc)
    need(
        Rmax < 2 * (x - theta).sin() and 2 * x.sin() + 2 * Rmax < 1,
        "base weight caps",
        A,
    )

    def hom(i, j):
        return Cf(
            a,
            S(T, i) if i else T,
            S(T, j) if j else T,
            (S(T, i) if i else T) - 2 * a - h0,
        )[2]

    Aq, Bq = hom(1, 0), hom(0, 1)
    Cq = hom(1, 1) - Aq - Bq
    need(d2(Pf, a, v) > 0, "P_tt(v) > 0", A)
    Zt = Cf(a, T, T, S(theta))[1]
    if spec["mode"] in ("first", "band68"):
        need(Zt > 0, "C_theta > 0", A)
    V0 = Cf(a, T, T, T - 2 * a)
    V0 = V0.min(
        hull(lo, hi).abs_upper()
        * (abs(Cf(a, S(T), T, S(T) - 2 * a)[1]) + abs(Cf(a, T, S(T), T - 2 * a)[1]))
    )
    subtract = b - theta
    sub = subtract.sin() + (b + theta).sin()
    need(sub > 0, "both base sines positive")
    for h in pieces(lo, hi, 64):
        t = v + h
        yl = y0 + beta * h
        z, u = t - a, t + a
        need(
            0 < theta < x < z - Hc and t < yl < u < b,
            "order7",
            A,
            h / D,
        )
        mn, kn = mk(a, t, x, yl, x)
        need(mn > Rmax * sub, "m lower", A, h / D)
        if spec["mode"] == "first":
            need(mn < 2 * (u - yl).sin() * (b - u).sin(), "m upper", A, h / D)
        else:
            need(
                mn - Rmin * sub < 2 * (u - yl).sin() * (b - u).sin(),
                "m upper (both atoms)",
                A,
                h / D,
            )
        need(kn > 0, "k", A)
        q = z - hull(arb(0), Hc)
        need(
            (t - yl).cos() > (t - x).cos() and (q - x).cos() > (q - yl).cos(),
            "A_z, A_t",
            A,
            h / D,
        )
        need(yl - x > 2 * (a + Hc), "y-x>=2j", A, h / D)
        lam = ((t - yl).cos() - (t - x).cos()) / (1 + (a + hull(arb(0), Hc)).cos())
        g2 = GP(a, S(t), x, S(yl, beta), x, S(t) - a - h0)[2]
        strength = g2 + R0 * (Aq + Bq) - R0 * abs(Cq)
        need(strength > 0, "curvature", A, h / D)
        mode = spec["mode"]
        if mode == "first":
            need(lam > R0 * Zt and Hc * lam > R0 * V0, "widen first", A, h / D)
        elif mode == "band68":
            need(lam > R0 * Zt, "widen 6-8", A, h / D)
        elif mode == "band9":
            need(strength > A_(".105"), "strength .105", A, h / D)
            short = R0 * Cf(a, t, T, S(t - 2 * a))[1] - lam
            if not short < 0:
                curv = R0 * 2 * Cf(a, t, T, S(theta))[2]
                need(
                    curv > 0
                    and h < 0
                    and short * short < 2 * curv * A_(".105") * h * h,
                    "band9 cost",
                    A,
                    h / D,
                )
        else:  # bands 10, 11

            def Lf(tt, ww, ll):
                thh = tt - 2 * a - h0
                lamh = ((tt - ll).cos() - (tt - x).cos()) / (1 + (a + h0).cos())
                return (
                    lamh - R0 * Cth(a, tt, ww, thh) - sigma * Cf(a, tt, ww, thh)
                )

            Lt = abs(Lf(S(t), T, S(yl, beta))[1])
            Ltp = abs(Lf(t, S(T), yl)[1])
            c2 = Cf(a, t, T, S(theta))
            need(c2[2] > 0, "C_thth > 0", A)
            kk = Rmin * c2[2] + sigma * c2[1]
            need(
                Lt < A_(".070")
                and Ltp < A_(".045")
                and strength > A_(".12")
                and 4 * A_(".12") * kk > sq(A_(".115")),
                "band10/11 quadratic",
                A,
                h / D,
            )


EXT = {  # band: (lo, hi, H, beta, sigma, mode), REPORT s.7 extension table
    6: ("-.805", ".805", "1.30", ".46", "0", "band68"),
    7: ("-.905", ".975", "1.51", ".46", "0", "band68"),
    8: ("-.558", ".608", "1.58", ".46", "0", "band68"),
    9: ("-.511", ".611", "1.62", ".68", "0", "band9"),
    10: ("-.552", ".612", "1.62", ".68", ".07", "band1011"),
    11: ("-.562", ".497", "1.62", ".68", ".07", "band1011"),
}
# s.8 local-contact ranges c-k .. c+j and predictor errors, bands 6-11 (f or p_W about c)
EXT8 = {
    6: (".8", ".8", ".005"),
    7: (".9", ".97", ".005"),
    8: (".55", ".6", ".008"),
    9: (".5", ".6", ".011"),
    10: (".54", ".6", ".012"),
    11: (".54", ".475", ".022"),
}


def spec_of(band: int) -> dict:
    lo, hi, H, beta, sigma, mode = EXT[band]
    return dict(
        lo=A_(lo), hi=A_(hi), H=A_(H), beta=A_(beta), sigma=A_(sigma), mode=mode
    )


# ---------------------------------------------------------------- units
def do_pcells() -> dict:
    # s.8 arithmetic: local radii cover contacts within .48/.41/.22/.10 of the predictor plus error .002
    for near, r in [(".48", ".483"), (".41", ".413"), (".22", ".223"), (".10", ".103")]:
        need(Fraction(near) + Fraction(".002") < Fraction(r), "radius arithmetic")
    n = 0
    t0 = time.time()
    for i in range(13360, 16100):  # cells [i, i+1] * .0005 deg
        lo, hi = arb(i) / 2000, arb(i + 1) / 2000
        a, am, A = cell(lo, hi)
        p = root_p(a, am, A)
        need(abs(p / D - pred_p(A)) < A_(".002"), "p predictor error", A)
        need(d2(Pf, a, p) > 0, "P_tt(p)")
        path_ok(a, p, 0, "p path")
        dp = -mixed(Pf, a, p) / d2(Pf, a, p)
        dB = da(Bf, a, p) + d1(Bf, a, p) * dp
        need(dB > 0, "B(p) increasing", A)
        # target: 1/P(p) - c*(A) >= 0 on the cell (envelope: d/da P(a, p(a)) = P_a)
        pm = root_p(am, am, arb(A.mid()))
        ex = 1 / Pf(am, pm) - target(0, arb(A.mid()))
        slope = da(Pf, a, p) / sq(Pf(a, p)) + target_slope(0, A) / D
        need(ex > abs(slope) * (a - am).abs_upper(), "target bands 0-3", A)
        if A.mid() > arb("7.96"):
            arcp = root_arc(a, am, A)
            v, d0, w = arcp
            e = v - a - w
            need(e > 0 and d0 > 0 and v - a > 17 * D, "arc basics", A)
            need(da(Pf, a, p) > F3(S(a), v, d0, w)[1], "P(p) - F* increasing", A)
            if A.mid() > arb("8.025"):
                _, X, Y = top(a, v)
                b = PI / 2 - a / 2
                need(e + d0 < a and d0 < a and w > 0, "arc path order", A)
                need(
                    2 * X * (17 * D).cos() > 1 and v - a < 17 * D + a and v + 2 * a < b,
                    "arc base",
                    A,
                )
                rr = v - d0
                need(Y > rr.sin() + rr.cos() * (d0 / 2).tan(), "T above V", A)
            upper_switch(a, p, arcp, A)
        else:
            band_r = (
                ".413"
                if A.mid() > arb("7.25")
                else ".223"
                if A.mid() > arb("6.85")
                else ".103"
            )
            lower_line(a, p, band_r, A)
        if A.mid() < arb("8.027"):
            x, y = links(a, p)
            need(y > x + 2 * a, "y > x + 2a", A)
        n += 1
    return {"cells": n, "seconds": round(time.time() - t0, 1)}


def do_fcells() -> dict:
    # s.8 arithmetic (exact decimals) for bands 4, 5 (predictor errors .0005, .002) and 6-11
    Fr = Fraction
    need(Fr(".1") + Fr(".0005") <= Fr(".166") and Fr(".165") + Fr(".0005") <= Fr(".166"), "band 4 cover")
    need(Fr(".45") + Fr(".002") <= Fr(".453"), "band 5 cover")
    for band, (k, j, err) in EXT8.items():
        lo, hi = Fr(EXT[band][0]), Fr(EXT[band][1])
        need(-(Fr(k) + Fr(err)) >= lo and Fr(j) + Fr(err) <= hi, "ext cover", band)
    n = 0
    t0 = time.time()
    for i in range(59000, 66830):  # cells [i, i+1] * .0001 deg
        lo, hi = arb(i) / 10000, arb(i + 1) / 10000
        a, am, A = cell(lo, hi)
        band = fband(A)
        f = root_f(a, am, A)
        errs = {
            4: ".0005",
            5: ".002",
            6: ".005",
            7: ".005",
            8: ".008",
            9: ".011",
            10: ".012",
            11: ".015",
        }
        need(abs(f / D - pred_c(A)) < A_(errs[band]), "f predictor error", A)
        path_ok(a, f, 0, "f path")
        fp = -da(Bf, a, f) / d1(Bf, a, f)
        need(mixed(Pf, a, f) + d2(Pf, a, f) * fp > 0, "P_t(a, f) increasing", A)
        fm = root_f(am, am, arb(A.mid()))
        ex = 1 / Pf(am, fm) - target(band, arb(A.mid()))
        slope = (da(Pf, a, f) + P_t(a, f) * fp) / sq(Pf(a, f)) + target_slope(
            band, A
        ) / D
        need(ex > abs(slope) * (a - am).abs_upper(), "target", band, A)
        dpos = -P_t(a, f)
        if band in (4, 5):
            r = ".453" if band == 5 else ".166"
            local7(
                a,
                f,
                arb(0),
                dpos,
                A,
                dict(
                    lo=-A_(r),
                    hi=A_(r),
                    H=A_("1.1"),
                    beta=A_(".54"),
                    sigma=arb(0),
                    mode="first",
                ),
            )
        else:
            need(dpos > 0, "P_t(f) < 0", A)
            if A.mid() > arb("5.9623"):
                local7(a, f, arb(0), dpos, A, spec_of(band))
        if band in (10, 11):
            pw = root_w(a, am, A)
            # switch checks
            dW = mixed(Wf, a, f) + d2(Wf, a, f) * fp
            need(dW > 0, "W_t(a, f) increasing", A)
            J = hull(f, pw)
            for j in pieces(J.lower() * 1, J.upper() * 1, 5):
                need(
                    d1(hgap, a, j) > 0 and d2(Wf, a, j) > 0,
                    "h' > 0, W_tt > 0 between",
                    A,
                )
            h0 = hgap(a, J)
            if A.mid() < arb("5.9624"):
                hw = hgap(a, pw)
                need(
                    abs(pw / D - pred_c(A))
                    < (A_(".022") if A.mid() < arb("5.96") else A_(".012")),
                    "pW error",
                    A,
                )
                need(hw < A_(".154") * D, "h0 cap", A)
                path_ok(a, pw, hw.max(arb(0)), "pW path")
                xw, yw = links(a, pw, hw)
                dw = -GP(a, S(pw), xw, yw, xw, S(pw) - a - hw)[1]
                need(dw > 0, "W-branch numerator", A)
                local7(a, pw, hw, dw, A, spec_of(band))
            del h0
        n += 1
    return {"cells": n, "seconds": round(time.time() - t0, 1)}


def point(sA: str):
    A = arb(sA)
    a = A * D
    return a, A


def do_points() -> dict:
    out = {}
    # a1
    for s, sign in [("8.02600023", -1), ("8.02600024", 1)]:
        a, A = point(s)
        p = root_p(a, a, A)
        v, d0, w = root_arc(a, a, A)
        diff = 2 * (Pf(a, p) - F3(a, v, d0, w))
        need(diff < 0 if sign < 0 else diff > 0, "a1 bracket", s)
        out["2(P-F*) " + s] = diff.str(5, radius=False)
    # a0
    for s, sign in [("6.68235328", -1), ("6.68235329", 1)]:
        a, A = point(s)
        p = root_p(a, a, A)
        Bv = Bf(a, p)
        need(Bv < 0 if sign < 0 else Bv > 0, "a0 bracket", s)
        need(abs(p / D - pred_c(A)) < A_(".019"), "p in the f box at a0")
    # a-
    for s, sign in [("5.96231165", -1), ("5.96231166", 1)]:
        a, A = point(s)
        f = root_f(a, a, A)
        wt = W_t(a, f)
        need(wt < 0 if sign < 0 else wt > 0, "a- bracket", s)
    a, A = point("6.4")
    f = root_f(a, a, A)
    val = 2 * Pf(a, f)
    need(abs(val - A_("2.23174464168916")) < A_("9e-16"), "2P(f) at 6.4", val)
    out["2P(f) 6.4"] = val.str(16)
    a, A = point("5.9")
    pw = root_w(a, a, A)
    hw = hgap(a, pw)
    val = 2 * Wf(a, pw)
    need(abs(pw / D - A_("30.25811030495")) < A_("4e-12"), "pW/D at 5.9", pw / D)
    need(abs(hw / D - A_(".1523136068974")) < A_("5e-14"), "h/D at 5.9", hw / D)
    need(abs(val - A_("2.235228716798")) < A_("5e-13"), "2W at 5.9", val)
    out["5.9 pW h 2W"] = [(pw / D).str(14), (hw / D).str(13), val.str(14)]
    a, A = point("8.05")
    v, d0, w = root_arc(a, a, A)
    out["2F* 8.05"] = (2 * F3(a, v, d0, w)).str(14)
    return out


UNITS = {"points": do_points, "pcells": do_pcells, "fcells": do_fcells}


def load() -> dict:
    return json.loads(PROGRESS.read_text()) if PROGRESS.exists() else {}


def main() -> None:
    arg = sys.argv[1] if len(sys.argv) > 1 else "run"
    prog = load()
    if arg == "status":
        for k in UNITS:
            print(k, prog.get(k, "not done"))
        return
    todo = list(UNITS) if arg == "run" else [arg]
    for k in todo:
        if k in prog and arg == "run":
            print(k, "done", prog[k], flush=True)
            continue
        res = UNITS[k]()
        prog = load()
        prog[k] = res
        PROGRESS.write_text(json.dumps(prog, indent=1))
        print(k, "CERTIFIED", res, flush=True)
    if all(k in load() for k in UNITS):
        print("ALL CERTIFIED")


if __name__ == "__main__":
    main()
