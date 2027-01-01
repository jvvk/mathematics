"""Certified independent recheck (Claude) of the RH2 analytic part, 8.05 to 9.651 degrees (report sections 1, 3, 4, 6).

Written from route-r2-RH2/REPORT.md; no code from route-r2-RH2 is used. The Jacobian and the a-derivatives were derived
by hand (the report's printed (3,3) entry 2L cos x + j omits a factor S: dW/dx = 2S cos x; used here: 2LS cos x + j).
Arb at 150 bits. Angles in radians internally; a in degrees in the interval grid.

Checks, on 1601 closed a-intervals of 0.001 degree covering [8.05, 9.651]:
 K  unique root (v, d, x) of system (1) in the 0.01-degree box about the predictor (Krawczyk, parameter ball);
 P  path conditions: 0 < x <= s < r < v < y < v + a < b, Y > height of H0, b - v - a > a, and if e > 0 also
    2 X cos 17 > 1 and v - a - 17 < a; x < 30;
 D  dependencies of cert_rh2.py: x >= 19.36 and d >= 7.05 for a >= 9.1, x >= 18.95 and d >= 6.4 below;
 M  section 4 measure on every trial contact range of the arc test (12 pieces): x + 2e < t - d, 0 < m < 2 sin(u - y),
    k > 0, F_tt > 0, and v inside the range; regime 2 (a >= 9.1) with e = 0, and e(v) = 0 there;
 T  transitions: (v - a - x)' < 0 and (F* - sec l)' > 0 on every interval (so a1, a2 unique), signs at the brackets;
 C  targets: c(a) <= 1/F*(a) on bands 0, 2, 3 (by F*(mid) and the mean value theorem with F*' = F_a).
"""

from __future__ import annotations

import sys

from flint import arb, arb_mat, ctx

ctx.prec = 150
DEG = arb.pi() / 180
PI2 = arb.pi() / 2
Q = arb


def pred(A: float) -> tuple[float, float, float]:
    """Report section 1 predictor (degrees)."""
    if A < 9.1:
        z = A - 8.7
        m = min(z, 0.0) ** 2
        return (
            28.0131 - 0.796 * z + 0.087 * m,
            6.9238 + 0.65 * z - 0.015 * z * z,
            19.24655 + 0.303 * z - 0.04 * m,
        )
    z = A - 9.63
    return (27.2751 - 0.794 * z, 7.5182 + 0.635 * z, 19.5279 + 0.303 * z)


class Pt:
    """All quantities of section 1 at (a, t, d, x) (radians, arb balls); e_mode: 'max' or 'zero'."""

    def __init__(self, a: arb, t: arb, d: arb, x: arb, e_mode: str = "max") -> None:
        self.a, self.t, self.d, self.x = a, t, d, x
        b = PI2 - a / 2
        self.b, self.S, self.C = b, b.sin(), b.cos()
        q = ((b - t - a) / 2).tan()
        self.q, self.L = q, -(1 + q * q) / 2
        self.X, self.Y = self.C + self.S * q, self.S - self.C * q
        self.y = t + d
        self.U = (a - d).cos() - q * (a - d).sin()
        self.W = 2 * self.S * x.sin() - (b - self.y).cos()
        self.e = Q(0) if e_mode == "zero" else (t - a - x).max(Q(0))
        self.sin_e, self.cos_e = self.e.sin(), self.e.cos()

    def G(self) -> arb_mat:
        return arb_mat(
            [
                [2 * self.X * self.x.cos() + 1 - 2 * self.cos_e],
                [2 * self.d.cos() - 1 - self.U],
                [1 + self.L * self.W - self.U - 2 * (1 - self.cos_e)],
            ]
        )

    def J(self) -> arb_mat:
        a, d, x, L, q, S, X = self.a, self.d, self.x, self.L, self.q, self.S, self.X
        j = 2 * self.sin_e
        sb_y = (self.b - self.y).sin()
        R = (a - d).sin() + q * (a - d).cos()  # dU/dd
        return arb_mat(
            [
                [2 * S * L * x.cos() + j, Q(0), -2 * X * x.sin() - j],
                [L * (a - d).sin(), -2 * d.sin() - R, Q(0)],
                [
                    -q * L * self.W - L * sb_y + L * (a - d).sin() - j,
                    -L * sb_y - R,
                    2 * L * S * x.cos() + j,
                ],
            ]
        )

    def Ga(self) -> arb_mat:
        a, d, x, q, S, C = self.a, self.d, self.x, self.q, self.S, self.C
        qa = -3 * (1 + q * q) / 4
        Xa = self.Y / 2 + S * qa
        Ua = -(a - d).sin() - qa * (a - d).sin() - q * (a - d).cos()
        La = -q * qa
        Wa = -C * x.sin() + (self.b - self.y).sin() / 2
        return arb_mat(
            [
                [2 * Xa * x.cos() - 2 * self.sin_e],
                [-Ua],
                [La * self.W + self.L * Wa - Ua + 2 * self.sin_e],
            ]
        )

    def F(self) -> arb:
        e = self.e
        return (
            self.t
            - self.d
            - self.x
            + 2 * self.d.sin()
            + self.X * (2 * self.x.sin() - self.y.sin())
            + self.Y * self.y.cos()
            - 2 * (e - e.sin())
        )

    def Fa(self) -> arb:
        q, S, C = self.q, self.S, self.C
        qa = -3 * (1 + q * q) / 4
        Xa, Ya = self.Y / 2 + S * qa, -self.X / 2 - C * qa
        return (
            Xa * (2 * self.x.sin() - self.y.sin())
            + Ya * self.y.cos()
            + 2 * (1 - self.cos_e)
        )

    def Ftt(self) -> arb:
        a, d, L, q = self.a, self.d, self.L, self.q
        return (
            -q * L * self.W
            - L * (self.b - self.y).sin()
            + L * (a - d).sin()
            - 2 * self.sin_e
        )


def ball(lo: arb, hi: arb) -> arb:
    return arb(lo.lower()).union(arb(hi.upper()))


def krawczyk(a: arb, centre: list[float], rad_deg: float) -> list[arb] | None:
    """Unique root in the box centre +- rad_deg (degrees) for every a in the ball a; returns a tight enclosure."""
    P = [Q(c) * DEG + arb(0, rad_deg) * DEG for c in centre]
    for it in range(6):
        m = [arb(p.mid()) for p in P]
        pm = Pt(a, *m)
        Jm = Pt(a.mid(), *m).J()
        H = arb_mat([[arb(Jm[i, j].mid()) for j in range(3)] for i in range(3)]).inv()
        H = arb_mat([[arb(H[i, j].mid()) for j in range(3)] for i in range(3)])
        JP = Pt(a, *P).J()
        M = arb_mat([[1, 0, 0], [0, 1, 0], [0, 0, 1]]) - H * JP
        dv = arb_mat([[P[i] - m[i]] for i in range(3)])
        K = arb_mat([[m[i]] for i in range(3)]) - H * pm.G() + M * dv
        if it == 0:
            norm_ok = all(
                sum(abs(M[i, j]).upper() for j in range(3)) < 1 for i in range(3)
            )
            inside = all(
                P[i].lower() < K[i, 0].lower() and K[i, 0].upper() < P[i].upper()
                for i in range(3)
            )
            if not (norm_ok and inside):
                return None
        P = [K[i, 0].intersection(P[i]) for i in range(3)]
    return P


def deriv(p: Pt) -> arb_mat:
    """(v', d', x') = -J^{-1} G_a, enclosed."""
    return -(p.J().inv() * p.Ga())


def m_piece(a: arb, d: arb, x: arb, tlo: arb, thi: arb, mode: str, depth: int) -> str:
    """Section 4 conditions for every trial t in [tlo, thi]; '' if all hold, else the failing name (after bisection)."""
    t = ball(tlo, thi)
    pt = Pt(a, t, d, x, mode)
    u, yt = t + a, t + d
    m = pt.W / (pt.b - u).sin()
    kk = ((u - yt).cos() - 2 * x.sin() * u.sin()) / (pt.b - u).sin()
    bad = ""
    # x + 2e < t - d: for e = 0 it is t - d - x > 0 (increasing in t), for e > 0 it is t < 2a + x - d
    e_pos = mode == "max" and (thi - a - x).upper() > 0
    if not (tlo - d - x > 0 and (not e_pos or 2 * a + x - d - thi > 0)):
        bad = "x+2e<r"
    elif not (m > 0 and m < 2 * (a - d).sin()):  # u - y = a - d
        bad = "m"
    elif not kk > 0:
        bad = "k"
    elif not pt.Ftt() > 0:
        bad = "Ftt"
    if bad and depth < 10:
        mid = (tlo + thi) / 2
        return m_piece(a, d, x, tlo, mid, mode, depth + 1) or m_piece(a, d, x, mid, thi, mode, depth + 1)
    return bad


def target_c(A: arb, k: int) -> tuple[arb, arb]:
    """Interpolation target c(A) and dc/dA (per degree), band chosen by the integer interval index k."""
    if k < 50:
        return Q("0.90057942") + Q("0.0027810") * (A - Q("8.075")), Q("0.0027810")
    Z = A - 9
    P = Q("0.90316755") + Q("0.0028056") * Z + Q("0.00000415") * Z * Z
    dP = Q("0.0028056") + 2 * Q("0.00000415") * Z
    if k >= 1050:
        return P, dP
    yy = (Q("8.7") - A).max(Q(0))
    return P + Q("0.000010") * yy**3, dP - 3 * Q("0.000010") * yy**2


def c_interval(lo: arb, hi: arb, k: int, depth: int) -> bool:
    """c(A) < 1/F*(A) on [lo, hi] by g(mid) + g'(interval) (A - mid), g = 1/F* - c, bisecting on failure."""
    mid = (lo + hi) / 2
    Am = float(mid.mid())
    Rm = krawczyk(mid * DEG, list(pred(Am)), 0.01)
    R = krawczyk(ball(lo, hi) * DEG, list(pred(Am)), 0.01)
    if Rm is not None and R is not None:
        pm, p = Pt(mid * DEG, *Rm), Pt(ball(lo, hi) * DEG, *R)
        cm, _ = target_c(mid, k)
        _, dc = target_c(ball(lo, hi), k)
        F = p.F()
        gprime = -p.Fa() * DEG / (F * F) - dc
        g = 1 / pm.F() - cm + gprime * (ball(lo, hi) - mid)
        if g > 0:
            return True
    if depth >= 8:
        return False
    return c_interval(lo, mid, k, depth + 1) and c_interval(mid, hi, k, depth + 1)


def main() -> int:
    fails: list[str] = []
    ok = lambda cond, msg: None if cond else fails.append(msg)
    n = 1601
    for k in range(n):
        Alo = Q("8.05") + Q(k) / 1000
        Ahi = Alo + Q(1) / 1000
        Amid = 8.05 + (k + 0.5) / 1000
        a = ball(Alo, Ahi) * DEG
        R = krawczyk(a, list(pred(Amid)), 0.01)
        if R is None:
            fails.append(f"K {Amid:.4f}")
            continue
        v, d, x = R
        p = Pt(a, v, d, x)
        A_up = Ahi.upper()
        tag = f"{Amid:.4f}"
        # P: path conditions
        e = p.e
        s, r, y = x + 2 * e, v - d, v + d
        ok(x > 0, f"P x>0 {tag}")  # s = x + 2e >= x since e >= 0
        ok(s < r < v < y < v + a and v + a < p.b, f"P order {tag}")
        H0y = r.sin() + (d / 2).tan() * r.cos()
        ok(p.Y > H0y, f"P Y>H0 {tag}")
        ok(p.b - v - a > a, f"P vertical {tag}")
        ok(x < 30 * DEG, f"P x<30 {tag}")
        if (v - a - x).upper() > 0:
            ok(
                2 * p.X * (17 * DEG).cos() > 1 and v - a - 17 * DEG < a,
                f"P e>0 base {tag}",
            )
        # D: dependencies of cert_rh2
        if k >= 1050:  # a >= 9.1 (integer test avoids ball ties)
            ok(x > Q("19.36") * DEG and d > Q("7.05") * DEG, f"D upper {tag}")
        else:
            ok(x > Q("18.95") * DEG and d > Q("6.4") * DEG, f"D lower {tag}")
        # M: section 4 measure over the trial contact ranges used by the arc test
        if k >= 1050:
            ranges = [(Q("27.12") * DEG, Q("28.55") * DEG, "zero")]
            ok(e.upper() == 0 or (v - a - x).upper() <= 0, f"M e(v)=0 {tag}")
        else:
            cap = (
                Q("20.58") if k < 50 else (Q("20.6") if k < 550 else Q("20.5"))
            )
            ranges = [(Q("27.1") * DEG, cap * DEG + a, "max")]
        for lo, hi, mode in ranges:
            ok(lo < v < hi, f"M v in range {tag}")
            for i in range(12):
                bad = m_piece(a, d, x, lo + (hi - lo) * i / 12, lo + (hi - lo) * (i + 1) / 12, mode, 0)
                ok(not bad, f"M {bad} {tag} {i}")
        # T: transition monotonicity on the whole interval
        dv = deriv(p)
        ok(dv[0, 0] - 1 - dv[2, 0] < 0, f"T a1 slope {tag}")
        l = arb.pi() / 6 - a / 2
        sec_d = -(1 / l.cos()) * l.tan() / 2
        ok(p.Fa() - sec_d > 0, f"T a2 slope {tag}")
        # C: target c <= 1/F*
        if k <= 1578:  # intervals meeting [8.05, 9.6282], clipped at 9.6282
            hiA = Q("9.6282") if k == 1578 else Ahi  # interval 1578 is [9.628, 9.629]
            ok(c_interval(Alo, hiA, k, 0), f"C target {tag}")
        if k % 200 == 0:
            print(f"  {Amid:.4f} done, failures so far {len(fails)}", flush=True)
    # transition brackets
    for name, lo, hi, fn in [
        ("a1", "8.73171960", "8.73171961", lambda p: p.t - p.a - p.x),
        (
            "a2",
            "9.62821864",
            "9.62821865",
            lambda p: p.F() - 1 / (arb.pi() / 6 - p.a / 2).cos(),
        ),
    ]:
        vals = []
        for A in (lo, hi):
            am = Q(A) * DEG
            Rm = krawczyk(am, list(pred(float(A))), 0.01)
            if Rm is None:
                fails.append(f"K bracket {name} {A}")
                vals.append(arb(0, 1))  # undecided sign
                continue
            vals.append(fn(Pt(am, *Rm)))
        sign_ok = (
            (vals[0] > 0 and vals[1] < 0)
            if name == "a1"
            else (vals[0] < 0 and vals[1] > 0)
        )
        ok(sign_ok, f"T bracket {name}")
        print(f"  {name}: values at bracket ends {vals[0].str(5)} {vals[1].str(5)}")
    print(f"intervals {n}; failures {len(fails)}: {fails[:10]}")
    print("RESULT:", "ALL CERTIFIED" if not fails else "FAILED")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
