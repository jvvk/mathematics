"""Certified independent recheck (Claude) of the RH1 parameter claims on [30, 60] deg (route-r1-RH/REPORT.md,
'Exact formula' and 'Verification of the parameters'). Own code, Arb at 150 bits; nothing from route-r1-RH.

Band A, [30, 37] in .01-deg cells (formula (1)): det < 0; L, x, d > 0; x' < 0, R' > 0, (Delta cos h)' > 0, Y' < 0
  (derivatives by power series in alpha); M < 2.09; d <= 15 deg; y < b. Y - 1 > 0 at 36, < 0 at 37, and alpha_1 in
  (36, 37) bracketed to the report's 36.374099323568.
Band B, [36, 60] in .01-deg cells (formula (2)): F_x < 0 on all of [0, pi/6] (monotonicity checked directly, not by
  the report's argument); the largest x with F >= 0 is enclosed; then x > 27 deg, d < 9 deg, a > 0, M < 2.09 (below
  45), M < 2.06 (45 on); a > y on [37, 42]; p < x on [42, 60]; Delta cos h > 1 and F(30 deg) < 0 on [36, 42];
  alpha_2, alpha_3 bracketed; M at 60 deg = sqrt 3 and table values.
"""

from __future__ import annotations

import sys

from flint import arb, arb_series, ctx

ctx.prec = 150
PI = arb.pi()
DEG = PI / 180
Q = arb


def base(al):
    h = al / 2
    b = PI / 2 - h
    p = b - al
    return h, b, p, b.sin(), b.cos()


def bandA(al):
    """Formula (1) quantities; al may be arb or arb_series."""
    h, b, p, S, C = base(al)
    d = (-(b + p).cos() / (2 * al.sin() + (b + p).sin())).atan()
    x, y = p - d, p + d
    a11, a12 = (p + x).sin(), 2 * y.sin() * p.cos()
    a21, a22 = (b + x).sin(), (b + y).sin()
    det = a11 * a22 - a12 * a21
    L = (a22 - a12) / det
    R = (a11 - a21) / det
    Delta = 2 * (L * x.sin() + R * y.sin())
    Y = 2 * d.cos() - Delta * x.cos()
    a = y
    M = 2 * (2 * d.sin() + a - y + a.cos() / S)
    return dict(h=h, b=b, p=p, d=d, x=x, y=y, det=det, L=L, R=R, Delta=Delta, Y=Y, M=M)


def band2(al, x, branch=None):
    """Formula (2) for x (arb or series); branch 'c' forces d = p - x, 'z' forces d = 0, None chooses/unions."""
    h, b, p, S, C = base(al)
    if branch == "c":
        d = p - x
    elif branch == "z":
        d = x * 0
    else:
        d = (p - x).max(arb(0))
    y = x + 2 * d
    a = b - (2 * S * x.sin()).acos()
    Delta = (2 * d.cos() - 1) / x.cos()
    q = ((b - a) / 2).sin() / ((b - a) / 2).cos()
    X = C + S * q
    F = 2 * X - Delta
    M = 2 * (2 * d.sin() + a - y + a.cos() / S)
    return dict(h=h, b=b, p=p, d=d, y=y, a=a, Delta=Delta, F=F, M=M)


def deriv_A(al, key):
    s = arb_series([al, 1], prec=2)
    v = bandA(s)
    if key == "Dcos":
        w = v["Delta"] * s.__class__([0]) if False else v["Delta"] * (s / 2).cos()
        return w[1]
    return v[key][1]


def check_A() -> int:
    assert abs(bandA(Q(30) * DEG)["d"] - 15 * DEG) < Q("1e-30")  # with d' < 0 below: d <= 15 deg
    n = 0
    for i in range(700):
        lo, hi = Q(30) + Q(i) / 100, Q(30) + Q(i + 1) / 100
        al = (lo * DEG).union(hi * DEG)
        v = bandA(al)
        assert v["det"] < 0 and v["L"] > 0 and v["x"] > 0 and v["d"] >= 0, (
            "A signs",
            i,
        )
        assert (
            deriv_A(al, "x") < 0
            and deriv_A(al, "R") > 0
            and deriv_A(al, "Dcos") > 0
            and deriv_A(al, "Y") < 0
        ), ("A derivs", i)
        assert (
            v["M"] < Q("2.09") and deriv_A(al, "d") < 0 and v["y"] < v["b"]
        ), ("A bounds", i)
        n += 1
    Y36 = bandA(Q(36) * DEG)["Y"] - 1
    Y37 = bandA(Q(37) * DEG)["Y"] - 1
    assert Y36 > 0 and Y37 < 0
    lo, hi = Q(36), Q(37)
    for _ in range(60):
        mid = (lo + hi) / 2
        s = bandA(mid * DEG)["Y"] - 1
        assert s > 0 or s < 0
        lo, hi = (mid, hi) if s > 0 else (lo, mid)
    a1 = (lo + hi) / 2
    assert abs(a1 - Q("36.374099323568")) < Q("1e-11"), a1
    print(f"band A: {n} cells OK; alpha_1 = {a1.str(16)}")
    return n


def root_x(al):
    """Largest x in [0, pi/6] with F >= 0, enclosed; F_x < 0 on [0, pi/6] checked on 64 boxes."""
    top = PI / 6
    for k in range(64):
        xb = (top * k / 64).union(top * (k + 1) / 64)
        h, b, p, S, C = base(al)
        # d = (p - x)_+ is not smooth at x = p: check F_x on both branches where applicable
        for br in ("c", "z"):
            if br == "c" and not (p - xb.lower() > 0 if isinstance(xb, arb) else True):
                continue
            if br == "z" and not (xb.upper() - p > 0):
                continue
            s = arb_series([xb, 1], prec=2)
            Fx_ = band2(al, s, br)["F"][1]
            assert Fx_ < 0, ("F_x not negative", br, k)
    if band2(al, top)["F"] >= 0:
        return top
    lo, hi = arb(0), top
    assert band2(al, lo)["F"] > 0
    for _ in range(80):
        mid = (lo + hi) / 2
        f = band2(al, mid)["F"]
        if f > 0:
            lo = mid
        elif f < 0:
            hi = mid
        else:
            break
    return lo.union(hi)


def cell_B(lo, hi, depth=0) -> int:
    """All band-B claims on [lo, hi] deg; on failure split in half (up to depth 8) before asserting."""
    al = (lo * DEG).union(hi * DEG)
    # x(alpha) is increasing (F_x < 0 checked in root_x, F_alpha > 0 checked here), so x lies between the
    # roots at the two endpoint angles, each computed at an exact point
    x = root_x(lo * DEG).union(root_x(hi * DEG))
    h_, b_, p_, S_, C_ = base(al)
    sa = arb_series([al, 1], prec=2)
    for br in ("c", "z"):
        if br == "c" and not (p_.upper() - x.lower() > 0):
            continue
        if br == "z" and not (x.upper() - p_.lower() > 0):
            continue
        if x.upper() < PI / 6:  # at the clip x = pi/6 the root does not move with F
            assert band2(sa, arb_series([x], prec=2), br)["F"][1] > 0, ("F_alpha", lo, br)
    v = band2(al, x)
    ok = x > 27 * DEG and v["d"] < 9 * DEG and v["a"] > 0
    ok = ok and v["M"] < (Q("2.09") if hi <= 45 else Q("2.06"))
    if hi <= 42 and lo >= 37:
        ok = ok and v["a"] > v["y"]
    if lo >= 42:
        ok = ok and v["p"] < x
    if hi <= 42:
        ok = ok and v["Delta"] * (al / 2).cos() > 1 and band2(al, 30 * DEG)["F"] < 0
    if ok:
        return 1
    assert depth < 8, ("band B fails", lo, hi, x, v["M"], v["d"], v["a"], v["y"])
    mid = (lo + hi) / 2
    return cell_B(lo, mid, depth + 1) + cell_B(mid, hi, depth + 1)


def check_B() -> int:
    n = 0
    for i in range(2400):
        n += cell_B(Q(36) + Q(i) / 100, Q(36) + Q(i + 1) / 100)

    # transition brackets alpha_2: F(p) = 0 in (40, 41); alpha_3: F(30 deg) = 0 in (45, 46)
    def bis(g, lo, hi):
        lo, hi = Q(lo), Q(hi)
        glo = g(lo)
        for _ in range(60):
            mid = (lo + hi) / 2
            s = g(mid)
            assert s > 0 or s < 0
            if (s > 0) == (glo > 0):
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2

    a2 = bis(lambda A: band2(A * DEG, base(A * DEG)[2])["F"], 40, 41)
    a3 = bis(lambda A: band2(A * DEG, 30 * DEG)["F"], 45, 46)
    assert abs(a2 - Q("40.955197931277")) < Q("1e-11") and abs(
        a3 - Q("45.942754469527")
    ) < Q("1e-11"), (a2, a3)
    M60 = band2(60 * DEG, root_x(60 * DEG))["M"]
    assert abs(M60 * (60 * DEG).sin() - Q(3).sqrt()) < Q("1e-20"), M60
    for A, E in (
        ("38", "1.278047867540"),
        ("40", "1.330361755346"),
        ("45", "1.452695351850"),
        ("50", "1.562377438849"),
    ):
        al = Q(A) * DEG
        val = band2(al, root_x(al))["M"] * al.sin()
        assert abs(val - Q(E)) < Q("1e-11"), (A, val)
    print(
        f"band B: {n} cells OK; alpha_2 = {a2.str(16)}, alpha_3 = {a3.str(16)}; E(60) = sqrt 3; table values match"
    )
    return n


def main() -> int:
    check_A()
    check_B()
    for A, E in (("30", "1.035276180410"), ("35", "1.194342923248")):
        al = Q(A) * DEG
        val = bandA(al)["M"] * al.sin()
        assert abs(val - Q(E)) < Q("1e-11"), (A, val)
    print("ALL CERTIFIED (RH1 [30, 60] parameter claims)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
