"""Claude: RT4 high.md 'Near equal thresholds in A' (local.py region), own code.
f = m - d/2, g = m + d/2 (left threshold f <= g), L = sqrt(1+m^2), a = m + 4[(1+km)/L - 1]/R, Z0 = a/(2m),
P0 = 4a/R, h = P0(1-b)/2, p = P0 - h, Rw = a + d Z0, Ru = a - d Z0, T = 2a, D = 1 + m a - d^2 Z0/2, and W1, U from
  (1+kf) W1 + (1+kg) U = D - P0,   (k-f) W1 - (k-g) U = d Z0 + b P0 (r-k)/2;   z = W1 - w, v = U - u.
1. sympy: slots 1-5 sum to (1, a) on each side, slots 1-6 (with down) to (1, -a), slots 0-6 to (D, +-d Z0);
   tangent minorants t(x) = L + m(x-m)/L <= sqrt(1+x^2) give mass_t - V(k,m) M = d/(2L(1+km)) [(k-m)(W1-U) - d Z0 L^2]
   with M = sqrt(1+a^2) and V(k,m) M = L(1+a^2)/(1+km) (V = W path length at m).
2. interval, on (k, m, d) boxes of the report's domain: masses >= 0, bracket > 0 (so mass >= mass_t >= V M), the
   two tight families (1-5, 1-6 per side, norm M exactly by 1.) are skipped, every other permitted interval
   (engine2.check with the late / early rules of case A) has |S| V(k,m) < mass. Lower bound mass / max|S| >= V(k,m)
   >= W(k) = min over m.
Domain (report): k in [.710,.730,.770,.880,.950,.970] with upper m .128,.128,.124,.118,.117 and b .070,.115,.160,
.275,.475; m >= .10; d in [0, .032]."""

import json
import os
import sys

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, ctx
from mpmath import mp, mpf

import engine2 as E
from boxes import ball

ctx.prec = 160
K, Mm, Dd, Bb = sp.symbols("k m d b", positive=True)


def sym_defs():
    k, m, d, b = K, Mm, Dd, Bb
    r = 1 / k
    R = k + r
    f, g = m - d / 2, m + d / 2
    L = sp.sqrt(1 + m * m)
    a = m + 4 * ((1 + k * m) / L - 1) / R
    Z0 = a / (2 * m)
    P0 = 4 * a / R
    h = P0 * (1 - b) / 2
    p = P0 - h
    w = (a + d * Z0) / R
    u = (a - d * Z0) / R
    T = 2 * a
    D = 1 + m * a - d * d * Z0 / 2
    W1s, Us = sp.symbols("W1 U")
    sol = sp.solve(
        [
            (1 + k * f) * W1s + (1 + k * g) * Us - (D - P0),
            (k - f) * W1s - (k - g) * Us - (d * Z0 + b * P0 * (r - k) / 2),
        ],
        [W1s, Us],
        dict=True,
    )[0]
    W1, U = sol[W1s], sol[Us]
    return dict(
        k=k,
        m=m,
        d=d,
        b=b,
        r=r,
        R=R,
        f=f,
        g=g,
        L=L,
        a=a,
        Z0=Z0,
        P0=P0,
        h=h,
        p=p,
        w=w,
        u=u,
        T=T,
        D=D,
        W1=W1,
        U=U,
        z=W1 - w,
        v=U - u,
    )


def arrays(S, nb=False):
    """left and right arrays (slot vectors) in the symbols of S (sympy) or arb values."""
    k, r, R = S["k"], S["r"], S["R"]
    A = lambda x: (R * x, R)
    B = lambda x: (1 + k * x, x - k)
    C = lambda x: (1 - r * x, -r - x)
    sc = lambda c, v: (c * v[0], c * v[1])

    def side(f, g, w, z, h, p, W1, U, T):
        return [
            sc(w, A(f)),
            sc(z, A(f)),
            sc(h, (1, r)),
            sc(p, (1, k)),
            sc(U, B(g)),
            sc(W1, C(f)),
            (0 * T, -T),
        ]

    Lft = side(S["f"], S["g"], S["w"], S["z"], S["h"], S["p"], S["W1"], S["U"], S["T"])
    Rgt = side(
        S["g"],
        S["f"],
        S["u"],
        S["v"],
        S["p"],
        S["h"],
        S["U"],
        S["W1"],
        R * (S["h"] + S["p"]) - S["T"],
    )
    return Lft, Rgt


def zero(e):
    e = sp.sympify(e)
    if e == 0:
        return True
    import random

    random.seed(11)
    for _ in range(3):
        sub = {
            K: sp.Float(random.uniform(0.71, 0.97), 30),
            Mm: sp.Float(random.uniform(0.10, 0.128), 30),
            Dd: sp.Float(random.uniform(0, 0.032), 30),
            Bb: sp.Float(random.uniform(0.07, 0.475), 30),
        }
        if abs(sp.N(e.subs(sub), 25)) > 1e-18:
            return False
    return sp.simplify(e) == 0


def sym_checks():
    S = sym_defs()
    Lf, Rg = arrays(S)
    out = {}
    for nm, arr, sgn in (("L", Lf, 1), ("R", Rg, -1)):
        s15 = [sum(arr[i][c] for i in range(1, 6)) for c in (0, 1)]
        s16 = [sum(arr[i][c] for i in range(1, 7)) for c in (0, 1)]
        s06 = [sum(arr[i][c] for i in range(7)) for c in (0, 1)]
        out[f"{nm} slots 1-5 = (1, a)"] = zero(s15[0] - 1) and zero(s15[1] - S["a"])
        out[f"{nm} slots 1-6 = (1, -a)"] = zero(s16[0] - 1) and zero(s16[1] + S["a"])
        out[f"{nm} slots 0-6 = (D, +-d Z0)"] = zero(s06[0] - S["D"]) and zero(
            s06[1] - sgn * S["d"] * S["Z0"]
        )
    k, m, d, L = S["k"], S["m"], S["d"], S["L"]
    tf = lambda x: L + m * (x - m) / L
    mass_t = S["h"] + S["p"] + S["W1"] * tf(S["f"]) + S["U"] * tf(S["g"])
    VM = L * (1 + S["a"] ** 2) / (1 + k * m)
    br = (k - m) * (S["W1"] - S["U"]) - d * S["Z0"] * L**2
    out["mass_t - V M = d/(2L(1+km)) bracket"] = zero(
        mass_t - VM - d / (2 * L * (1 + k * m)) * br
    )
    # V(k,m) M = L(1+a^2)/(1+km): W path length V = 2 sqrt(X^2 + (H+h)^2), X = L/(2(1+km)), (H+h)/X = a
    X = L / (2 * (1 + k * m))
    hW = (1 - 2 * X) / S["R"]
    HW = hW + m * X
    out["(H+h)/X = a"] = zero((HW + hW) / X - S["a"])
    A_ = S["D"] - S["P0"]
    C_ = d * S["Z0"] + S["b"] * S["P0"] * (S["r"] - k) / 2
    dif = (C_ * (1 + k * m) - d * A_ / 2) / ((k - m) * (1 + k * m) + k * d * d / 4)
    tot = (A_ + k * d * dif / 2) / (1 + k * m)
    out["W1, U by difference and sum = solve"] = zero((tot + dif) / 2 - S["W1"]) and zero((tot - dif) / 2 - S["U"])
    out["control: slots 1-5 != (1, 1.01 a)"] = not zero(
        sum(Lf[i][1] for i in range(1, 6)) - 1.01 * S["a"]
    )
    return out


# ---------------------------------------------------------------- interval part
SD = sym_defs()
NAMES = ["h", "p", "w", "z", "u", "v", "T", "W1", "U", "a", "L", "D", "Z0"]
FUN = sp.lambdify(
    (K, Mm, Dd, Bb), [SD[n] for n in NAMES], modules=[{"sqrt": lambda v: v.sqrt()}]
)
BR = sp.lambdify(
    (K, Mm, Dd, Bb),
    (K - Mm) * (SD["W1"] - SD["U"]) - Dd * SD["Z0"] * SD["L"] ** 2,
    modules=[{"sqrt": lambda v: v.sqrt()}],
)


def el(side, phi, vec, tags):
    return E.Elem("atom", side, phi, phi, vec, tags, float(phi.mid()), float(phi.mid()))


def lists(k, f, g, V):
    h, p, w, z, u, v, T, W1, U = [
        V[n] for n in ("h", "p", "w", "z", "u", "v", "T", "W1", "U")
    ]
    r = 1 / k
    R = k + r
    t = k.atan()
    A = lambda x: (R * x, R)
    B = lambda x: (1 + k * x, x - k)
    C = lambda x: (1 - r * x, -r - x)
    sc = lambda c, vv: (c * vv[0], c * vv[1])

    def side(nm, f, g, w, z, h, p, W1, U, T):
        return [
            el(nm, f.atan(), sc(w, A(f)), {"s0", "LATE"}),
            el(nm, f.atan(), sc(z, A(f)), {"s1", "EARLY"}),
            el(nm, t, sc(h, (1, r)), {"s2"}),
            el(nm, E.PI / 2 - t, sc(p, (1, k)), {"s3"}),
            el(nm, E.PI / 2 + t - g.atan(), sc(U, B(g)), {"s4"}),
            el(nm, E.PI - t + f.atan(), sc(W1, C(f)), {"s5"}),
            el(nm, E.PI, (arb(0), -T), {"down"}),
        ]

    return (
        side("L", f, g, w, z, h, p, W1, U, T),
        side("R", g, f, u, v, p, h, U, W1, R * (h + p) - T),
    )


TIGHT = {(1, 5), (1, 6)}


def values(k, m, d, b):
    """masses on a box, W1 and U through difference and sum (well conditioned; equal to the sympy solve, sym_checks)."""
    r = 1 / k
    R = k + r
    L = (1 + m * m).sqrt()
    a = m + 4 * ((1 + k * m) / L - 1) / R
    Z0 = a / (2 * m)
    P0 = 4 * a / R
    h = P0 * (1 - b) / 2
    p = P0 - h
    w = (a + d * Z0) / R
    u = (a - d * Z0) / R
    D = 1 + m * a - d * d * Z0 / 2
    A = D - P0
    C = d * Z0 + b * P0 * (r - k) / 2
    diff = (C * (1 + k * m) - d * A / 2) / ((k - m) * (1 + k * m) + k * d * d / 4)
    total = (A + k * d * diff / 2) / (1 + k * m)
    W1, U = (total + diff) / 2, (total - diff) / 2
    return dict(h=h, p=p, w=w, z=W1 - w, u=u, v=U - u, T=2 * a, W1=W1, U=U, a=a, L=L, D=D, Z0=Z0)


def box(k0, k1, m0, m1, d0, d1, bq):
    k, m, d, b = ball(k0, k1), ball(m0, m1), ball(d0, d1), arb(bq)
    vals = values(k, m, d, b)
    if not all(vals[n] > 0 for n in ("h", "p", "w", "z", "u")) or not (
        vals["v"] >= 0 or True
    ):
        return "mass sign"
    if not (vals["v"] > 0):
        return "v sign"
    if not ((k - m) * (vals["W1"] - vals["U"]) - d * vals["Z0"] * vals["L"] ** 2 > 0):
        return "bracket"
    f, g = m - d / 2, m + d / 2
    if not (f >= 0):
        return "f < 0"
    # angular order certified
    t = k.atan()
    angs = [
        f.atan(),
        t,
        E.PI / 2 - t,
        E.PI / 2 + t - g.atan(),
        E.PI - t + f.atan(),
        E.PI,
    ]
    angs_r = [
        g.atan(),
        t,
        E.PI / 2 - t,
        E.PI / 2 + t - f.atan(),
        E.PI - t + g.atan(),
        E.PI,
    ]
    for an in (angs, angs_r):
        if not all(an[i + 1] - an[i] > 0 for i in range(len(an) - 1)):
            return "order"
    mass = (
        vals["h"]
        + vals["p"]
        + vals["W1"] * (1 + f * f).sqrt()
        + vals["U"] * (1 + g * g).sqrt()
    )
    # V(k, m) as a lower-bound target: V = L(1+a^2)/((1+km) M) = L M/(1+km)
    Mn = (1 + vals["a"] ** 2).sqrt() * SCALE
    Vt = vals["L"] * Mn / (1 + k * m)
    # full suffix (0,6) = (D, +-dZ0) (sym_checks): closed form, far tighter than the vector sum
    if not (vals["D"] ** 2 + (d * vals["Z0"]) ** 2 < Mn * Mn):
        return "closed (0, 6)"
    # (2,5) = slots 1-5 minus slot 1 = (1 - R z f, a - R z) (left; right with v, g): closed form
    R_ = k + 1 / k
    for zz, xx in ((vals["z"], f), (vals["v"], g)):
        if not ((1 - R_ * zz * xx) ** 2 + (vals["a"] - R_ * zz) ** 2 < Mn * Mn):
            return "closed (2, 5)"
    # mass >= V M (bracket > 0), so |S| < M implies |S| V < mass
    for lst in lists(k, f, g, vals):
        ok, why, _ = E.check(
            lst, Mn, arb(1), skip_family=False,
            skip=lambda i, j, l, hd: (i, j) in TIGHT or (i, j) in ((0, 6), (2, 5)),
        )
        if not ok:
            return f"{lst[0].side} {why[:2]}"
    return "ok"


DOM = [
    ("0.710", "0.730", "0.128", "0.070"),
    ("0.730", "0.770", "0.128", "0.115"),
    ("0.770", "0.880", "0.124", "0.160"),
    ("0.880", "0.950", "0.118", "0.275"),
    ("0.950", "0.970", "0.117", "0.475"),
]


def cover(k0, k1, m0, m1, d0, d1, bq, depth=0, maxd=18):
    r = box(k0, k1, m0, m1, d0, d1, bq)
    if r == "ok":
        return 1, []
    if depth >= maxd:
        return 0, [(float(k0), float(m0), float(d0), r)]
    w = [(k1 - k0), 6 * (m1 - m0), (d1 - d0)]
    i = w.index(max(w))
    s = [[k0, k1], [m0, m1], [d0, d1]]
    lo, hi = s[i]
    mid = (lo + hi) / 2
    n, bad = 0, []
    for part in ((lo, mid), (mid, hi)):
        s2 = [list(x) for x in s]
        s2[i] = list(part)
        a_, b_ = cover(
            s2[0][0],
            s2[0][1],
            s2[1][0],
            s2[1][1],
            s2[2][0],
            s2[2][1],
            bq,
            depth + 1,
            maxd,
        )
        n += a_
        bad += b_
        if len(bad) > 10:
            break
    return n, bad


def run():
    prog = "rt4_high_local.json"
    st = json.load(open(prog)) if os.path.exists(prog) else {}
    if "sympy" not in st:
        st["sympy"] = sym_checks()
        json.dump(st, open(prog, "w"), indent=1)
    print("sympy", st["sympy"], flush=True)
    for lo, hi, mup, bq in DOM:
        a, bnd = mpf(lo), mpf(hi)
        nu = 20
        for i in range(nu):
            x, y = a + (bnd - a) * i / nu, a + (bnd - a) * (i + 1) / nu
            key = f"{mp.nstr(x, 10)}"
            if key in st and not (st[key][1] and DEEP):
                continue
            n, bad = cover(
                x, y, mpf("0.10"), mpf(mup), mpf(0), mpf("0.032"), bq, 0, 22 if DEEP else 18
            )
            st[key] = [n, bad]
            json.dump(st, open(prog, "w"), indent=1)
            print(key, n, bad[:2], flush=True)
    tot = sum(v[0] for kk, v in st.items() if kk not in ("sympy", "controls"))
    print(
        "TOTAL boxes",
        tot,
        "fails",
        sum(len(v[1]) for kk, v in st.items() if kk not in ("sympy", "controls")),
    )


DEEP = "deep" in sys.argv
SCALE = arb(1)


def controls():
    """each must leave failures: norm bound x.995; b of the .710 row on the .950 row; m ceiling raised to .135."""
    global SCALE
    out = {}
    SCALE = arb("0.995")
    out["M x .995 fails"] = bool(cover(mpf("0.95"), mpf("0.951"), mpf("0.10"), mpf("0.117"), mpf(0), mpf("0.032"), "0.475", 0, 10)[1])
    SCALE = arb(1)
    out["b .070 on .950 row fails"] = bool(cover(mpf("0.95"), mpf("0.951"), mpf("0.10"), mpf("0.117"), mpf(0), mpf("0.032"), "0.070", 0, 10)[1])
    out["m to .135 fails"] = bool(cover(mpf("0.95"), mpf("0.951"), mpf("0.117"), mpf("0.135"), mpf(0), mpf("0.032"), "0.475", 0, 10)[1])
    return out


if __name__ == "__main__":
    if sys.argv[1:2] == ["controls"]:
        c = controls()
        print(c)
        st = json.load(open("rt4_high_local.json"))
        st["controls"] = c
        json.dump(st, open("rt4_high_local.json", "w"), indent=1)
    elif sys.argv[1:2] == ["sym"]:
        print(sym_checks())
    else:
        run()
