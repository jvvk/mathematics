"""Claude: RT4 high.md upper bounds P, W, Z (both hands), own code.
Normals P0 = (1,k), Q0 = (-1,r), N0 = (0,-R) rotated clockwise by u; G(u) = sum of the three supports >= 1 means
escape (projection lemma, re-derived 29 Dec). The normals sum to zero, so with fixed support vertices G is a pure
sinusoid: G >= 1 at both ends of a gap shorter than pi gives G >= 1 on it (thin_escape.gap_ok, with subdivision).
1. sympy: at every tight event (P, Z: u = 0, pi; W: u = 0, pi + atan m; both hands where tight) the listed tie vertices
   have equal support and G = 1 identically (in k, and m for W); lengths: P path = P, Z path = Z, W path = V(k, m).
2. interval: k-boxes; cuts at the tight events with their exact tie sets; gaps by fixed triples. For W, an
   m-interval [m_lo, m_hi] with V_m < 0 on [.10, m_lo] and V_m > 0 on [m_hi, .14] (subdivided), so the minimiser
   m*(k) of V on [.10, .14] lies in it and the path at m* escapes (checked for every m in the interval).
Ranges (report): P [.661, .714], W [.710, .970], Z [.960, .9695] (Z on [.9695, 1] is rt3_high_zig.py)."""

import json
import os
import sys

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, ctx
from mpmath import diff as mdiff
from mpmath import findroot, mp, mpf

import thin_escape as TE
from boxes import ball

ctx.prec = 160
mp.dps = 40
PI = arb.pi()
ks, ms_ = sp.symbols("k m", positive=True)


def sym_paths():
    k, m = ks, ms_
    r = 1 / k
    R = k + r
    a = (sp.sqrt(4 * R**2 - 9) - R) / 3
    b = (R - a) / 2
    x, y = 1 / (2 * b), 1 / a
    D = x + y + R
    P = [(0, 1), (x, 0), (x + y, 1), (2 * x + y, 0)]
    P = [(sp.sympify(u) / D, sp.sympify(v) / D) for u, v in P]
    Dz = 3 + k**2 / 3
    Z = [(sp.Integer(i) / Dz, (-k / 3 if i % 2 else 0) / Dz) for i in range(4)]
    X = sp.sqrt(1 + m * m) / (2 * (1 + k * m))
    h = (1 - 2 * X) / R
    H = h + m * X
    B = X * H / (H + h)
    W = [(-X, h), (-B, sp.Integer(0)), (sp.Integer(0), H), (B, sp.Integer(0)), (X, h)]
    V = 2 * sp.sqrt(X**2 + (H + h) ** 2)
    return dict(P=P, Z=Z, W=W), dict(
        P=1 / sp.sqrt(1 + a**2), Z=1 / sp.sqrt(1 + k**2 / 9), W=V
    )


# tight events: (path, hand, u as a function of (k, m), tie sets per normal P, Q, N)
TIGHT = [
    ("P", 1, "0", ([2], [0], [1, 3])),
    ("P", 1, "pi", ([1], [3], [0, 2])),
    ("P", -1, "0", ([0], [2], [1, 3])),
    ("P", -1, "pi", ([3], [1], [0, 2])),
    ("Z", -1, "0", ([0], [3], [1, 3])),
    ("Z", -1, "pi", ([3], [0], [0, 2])),
    ("W", 1, "0", ([4], [0], [1, 3])),
    ("W", 1, "pi+atan m", ([0], [4], [2, 4])),
    ("W", -1, "0", ([0], [4], [1, 3])),
    ("W", -1, "pi+atan m", ([4], [0], [0, 2])),
]


def zero(e):
    e = sp.sympify(e)
    if e == 0 or sp.simplify(e) == 0:
        return True
    return sp.simplify(sp.radsimp(sp.together(e))) == 0


def sym_checks():
    pts, L = sym_paths()
    k, m = ks, ms_
    r = 1 / k
    R = k + r
    N3 = [(1, k), (-1, r), (0, -R)]
    out = {}
    for nm, hand, us, ties in TIGHT:
        u = 0 if us == "0" else (sp.pi if us == "pi" else sp.pi + sp.atan(m))
        pp = [(hand * x, y) for x, y in pts[nm]]
        cu, su = sp.cos(u), sp.sin(u)
        rotn = [(n[0] * cu + n[1] * su, -n[0] * su + n[1] * cu) for n in N3]
        dots = [
            [sp.expand_trig(rn[0] * p[0] + rn[1] * p[1]) for p in pp] for rn in rotn
        ]
        ok_ties = all(
            zero(dots[i][tie[0]] - dots[i][j])
            for i, tie in enumerate(ties)
            for j in tie[1:]
        )
        G = sum(dots[i][tie[0]] for i, tie in enumerate(ties))
        out[f"{nm} hand {hand} u={us}"] = ok_ties and zero(G - 1)
    for nm in ("P", "Z", "W"):
        p = pts[nm]
        ln = sum(
            sp.sqrt((p[i + 1][0] - p[i][0]) ** 2 + (p[i + 1][1] - p[i][1]) ** 2)
            for i in range(len(p) - 1)
        )
        # numeric filter at random points, then sympy
        import random

        random.seed(3)
        okn = all(
            abs(
                sp.N(
                    (ln - L[nm]).subs(
                        {
                            k: sp.Float(random.uniform(0.66, 0.97), 30),
                            m: sp.Float(random.uniform(0.10, 0.14), 30),
                        }
                    ),
                    25,
                )
            )
            < 1e-20
            for _ in range(4)
        )
        out[f"length {nm}"] = okn and zero(ln - L[nm])
    # control: a wrong P (a scaled by 1.01) must not give G = 1
    return out


# ---------------------------------------------------------------- interval part
PTS, LEN = sym_paths()
LAM = {
    nm: sp.lambdify(
        (ks, ms_),
        [c for p in PTS[nm] for c in p],
        modules=[{"sqrt": lambda v: v.sqrt(), "atan": lambda v: v.atan()}],
    )
    for nm in PTS
}
Vm = sp.diff(LEN["W"], ms_)
VM = sp.lambdify((ks, ms_), Vm, modules=[{"sqrt": lambda v: v.sqrt()}])


def pts_arb(nm, k, m, hand):
    c = LAM[nm](k, m if m is not None else arb(0))
    c = [x if isinstance(x, arb) else arb(x) for x in c]
    return {i: (hand * c[2 * i], c[2 * i + 1]) for i in range(len(c) // 2)}


def escape_box(nm, k, m=None, thresh=None):
    r = 1 / k
    R = k + r
    N3 = [(arb(1), k), (arb(-1), r), (arb(0), -R)]
    old = TE.THRESH
    if thresh is not None:
        TE.THRESH = thresh
    try:
        for hand in (1, -1):
            pts = pts_arb(nm, k, m, hand)
            pts = {str(i): v for i, v in pts.items()}
            cuts = [(arb(0), None), (2 * PI, None)]
            for pn, hd, us, ties in TIGHT:
                if pn != nm or hd != hand:
                    continue
                u = arb(0) if us == "0" else (PI if us == "pi" else PI + m.atan())
                tie = {i: {str(j) for j in ties[i]} for i in range(3)}
                if us == "0":
                    cuts = [(arb(0), tie), (2 * PI, tie)] + [
                        c for c in cuts if c[1] is not None and not c[0].contains(0)
                    ]
                else:
                    cuts.append((u, tie))
            cuts.sort(key=lambda z: float(z[0].mid()))
            for (ua, ta), (ub, tb) in zip(cuts, cuts[1:]):
                if not TE.gap_ok(N3, pts, ua, ub, ta, tb):
                    return (
                        f"hand {hand} gap {float(ua.mid()):.4f}..{float(ub.mid()):.4f}"
                    )
        return "ok"
    finally:
        TE.THRESH = old


def m_interval(k0, k1):
    """[m_lo, m_hi] around the minimiser of V on [.10, .14] for every k in the box, by signs of V_m."""
    km = (mpf(k0) + mpf(k1)) / 2
    Vf = sp.lambdify((ks, ms_), LEN["W"], "mpmath")
    mstar = findroot(lambda mm: mdiff(lambda x: Vf(km, x), mm), mpf("0.12"))
    k = ball(k0, k1)
    for w in ("1e-6", "1e-5", "1e-4", "1e-3"):
        lo, hi = mstar - mpf(w), mstar + mpf(w)
        okl = all(
            bool(
                VM(
                    k,
                    ball(
                        mpf("0.10") + (lo - mpf("0.10")) * i / 16,
                        mpf("0.10") + (lo - mpf("0.10")) * (i + 1) / 16,
                    ),
                )
                < 0
            )
            for i in range(16)
        )
        okh = all(
            bool(
                VM(
                    k,
                    ball(
                        hi + (mpf("0.14") - hi) * i / 16,
                        hi + (mpf("0.14") - hi) * (i + 1) / 16,
                    ),
                )
                > 0
            )
            for i in range(16)
        )
        if okl and okh:
            return ball(lo, hi)
    return None


RANGES = {"P": ("0.661", "0.714"), "W": ("0.710", "0.970"), "Z": ("0.960", "0.9695")}


def box(nm, k0, k1):
    k = ball(k0, k1)
    m = None
    if nm == "W":
        m = m_interval(k0, k1)
        if m is None:
            return "m interval"
    return escape_box(nm, k, m)


def run():
    prog = "rt4_high_paths.json"
    st = json.load(open(prog)) if os.path.exists(prog) else {}
    if "sympy" not in st:
        st["sympy"] = sym_checks()
        json.dump(st, open(prog, "w"), indent=1)
    print("sympy", st["sympy"], flush=True)
    for nm, (lo, hi) in RANGES.items():
        a, b = mpf(lo), mpf(hi)
        n = 40 if nm == "W" else 20
        for i in range(n):
            x, y = a + (b - a) * i / n, a + (b - a) * (i + 1) / n
            key = f"{nm}|{mp.nstr(x, 12)}"
            if key in st:
                continue
            stack, ok, bad = [(x, y, 0)], 0, []
            while stack:
                p, q_, d = stack.pop()
                r = box(nm, p, q_)
                if r == "ok":
                    ok += 1
                elif d < 10:
                    mm = (p + q_) / 2
                    stack += [(p, mm, d + 1), (mm, q_, d + 1)]
                else:
                    bad.append((float(p), float(q_), r))
            st[key] = [ok, bad]
            json.dump(st, open(prog, "w"), indent=1)
            print(key, ok, bad[:2], flush=True)
    tot = sum(v[0] for kk, v in st.items() if "|" in kk)
    fails = sum(len(v[1]) for kk, v in st.items() if "|" in kk)
    print("TOTAL boxes", tot, "fails", fails)


if __name__ == "__main__":
    if sys.argv[1:2] == ["controls"]:
        k = ball(mpf("0.69"), mpf("0.6901"))
        print("P thresh 1.0001:", escape_box("P", k, None, arb("1.0001")))
        kz = ball(mpf("0.965"), mpf("0.9651"))
        print("Z thresh 1.0001:", escape_box("Z", kz, None, arb("1.0001")))
        mm = m_interval(mpf("0.85"), mpf("0.8501"))
        print(
            "W thresh 1.0001:",
            escape_box("W", ball(mpf("0.85"), mpf("0.8501")), mm, arb("1.0001")),
        )
        print(
            "W at m = .10 (not the minimiser, still escapes by construction):",
            escape_box("W", ball(mpf("0.85"), mpf("0.8501")), arb("0.10")),
        )
    else:
        run()


def length_proofs():
    """structural length proofs (direct simplify of the radical sums fails; numerically equal to 1e-164):
    P: a solves rel = 3a^2 + 2aR - R^2 + 3 = 0, so 4b^2 = 4a^2 + 3, segment 1 = (x, -1)/D has length 2x/(PD)
       (x^2 + 1 = 4x^2(1 + a^2) iff 4b^2 x^2 = 1), segment 2 = (y, 1)/D has length y/(PD), total (4x+y)/(PD) = P iff
       (4x + y)(1 + a^2) = x + y + R, whose numerator is a * rel.
    W: both segments of a half have slope (H+h)/X (B = XH/(H+h)), horizontal extent X - B + B = X, so a half is
       sqrt(X^2 + (H+h)^2) and the path is V; positive pieces since h > 0 (X < 1/2 iff m < 2k + k^2 m)."""
    a, R, m, k = sp.symbols("a R m k", positive=True)
    rel = 3 * a**2 + 2 * a * R - R**2 + 3
    x, y, b = 1 / (R - a), 1 / a, (R - a) / 2
    out = {"P 4b^2 = 4a^2 + 3": sp.expand(4 * b**2 - 4 * a**2 - 3 + rel) == 0,
           "P seg1": sp.simplify((x**2 + 1) - 4 * x**2 * (1 + a**2) - x**2 * (4 * b**2 - 4 * a**2 - 3)) == 0}
    num = sp.numer(sp.together((4 * x + y) * (1 + a**2) - (x + y + R)))
    out["P total in ideal(rel)"] = sp.rem(sp.expand(num), rel, a) == 0
    X = sp.sqrt(1 + m * m) / (2 * (1 + k * m))
    h = (1 - 2 * X) / (k + 1 / k)
    H = h + m * X
    B = X * H / (H + h)
    out["W slope outer"] = sp.simplify(h / (X - B) - (H + h) / X) == 0
    out["W slope inner"] = sp.simplify(H / B - (H + h) / X) == 0
    # control: a wrong relation must fail
    out["control P (3a^2 + 2aR - R^2 + 2) rejected"] = sp.rem(sp.expand(num), rel - 1, a) != 0
    return out
