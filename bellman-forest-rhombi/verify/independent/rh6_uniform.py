"""Certified independent recheck of the round-6 uniform inequalities (route-r6-RH6/REPORT.md), own code.

Written from the REPORT text only; shares no code with constants.py, localize.py, charges.py, pressure_check.py,
counts.py. Every claim is evaluated from the report's own definitions with the TRUE functions
    k(x) = (1 - cos ax)/a^2,  j(x) = sin(ax)/a,  T(g) = tan(ag/2)/a,  c(z) = 2(z - sin z),  D_s(d) = d - sin d + s(1 - cos d)
in Arb ball arithmetic on closed cells that cover a in [0, .085] (and the other variables), with adaptive bisection.
Codex's files instead bound these functions by polynomials at a = .085 and use monotonicity in a.

Units (each saves to progress_rh6_uniform.json; finished units are skipped; --redo U reruns one):
  scalars   the scalar constants of the report, section by section (about 80 claims)
  localize  the upper comparison path, the five affine contradiction tests and the localization consequences
  charges   the two-variable inequality (B) on [0,1]^2 and the one-variable cluster bounds
  pressure  the pressure inequalities on .75 <= U <= 1, .396 <= V <= .604
  counts    the optional five-count bound (central derivatives on the localization domain)
Status: python3 -B rh6_uniform.py --status
"""

from __future__ import annotations

import json
import math
import sys
import time
from collections.abc import Callable, Sequence
from fractions import Fraction as Fr
from pathlib import Path

from flint import arb, ctx, fmpq

ctx.prec = 96
HERE = Path(__file__).resolve().parent
PROG = HERE / "progress_rh6_uniform.json"
AMAX = Fr(85, 1000)
PI = arb.pi()


def Q(x) -> arb:
    """exact rational (string or Fraction) as an arb ball"""
    f = Fr(x)
    return arb(fmpq(f.numerator, f.denominator))


def iv(lo, hi) -> arb:
    """ball containing the closed interval [lo, hi] (rationals)"""
    return Q(lo).union(Q(hi))


def lo(x: arb) -> float:
    return float(x.lower().mid())


def pos(x: arb) -> bool:
    return bool(x > 0)


def amin(x: arb, y: arb) -> arb:
    """ball containing min over the two balls (pointwise min of enclosed values)"""
    l = min(y.lower(), x.lower())
    h = min(y.upper(), x.upper())
    return l.union(h)


def amax(x: arb, y: arb) -> arb:
    l = max(y.lower(), x.lower())
    h = max(y.upper(), x.upper())
    return l.union(h)


# ---------------- scaled functions, stable at a = 0 ----------------
def kf(x: arb, a: arb) -> arb:
    """(1 - cos ax)/a^2 = (x^2/2) sinc(ax/2)^2"""
    s = (a * x / 2).sinc()
    return x * x / 2 * s * s


def jf(x: arb, a: arb) -> arb:
    """sin(ax)/a = x sinc(ax)"""
    return x * (a * x).sinc()


def Tf(g: arb, a: arb) -> arb:
    """tan(ag/2)/a = (g/2) sinc(ag/2)/cos(ag/2)"""
    w = a * g / 2
    return g / 2 * w.sinc() / w.cos()


def kr(x: arb, a: arb) -> arb:
    """k(x)/x^2 = sinc(ax/2)^2 / 2"""
    s = (a * x / 2).sinc()
    return s * s / 2


def cratio(w: arb) -> arb:
    """(w - sin w)/w^3 for |w| <= .1: alternating series 1/6 - w^2/120 + w^4/5040 - ..., remainder <= next term"""
    w2 = w * w
    ser = Q(Fr(1, 6)) - w2 / 120 + w2 * w2 / 5040
    return ser + arb(0, 1) * (w2 * w2 * w2 / 362880).upper()


def polymul(p: list[Fr], q: list[Fr]) -> list[Fr]:
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for k, y in enumerate(q):
            r[i + k] += x * y
    return r


def cN(z: arb, a: arb) -> arb:
    """c(az)/a^3 = 2(az - sin az)/a^3, stable: 2 z^3 * (w - sin w)/w^3 with w = az"""
    w = a * z
    # (w - sin w)/w^3 = 1/6 - w^2/120 + ... ; enclose by series with remainder for |w| <= .1
    w2 = w * w
    ser = Q(Fr(1, 6)) - w2 / 120 + w2 * w2 / 5040 - w2 * w2 * w2 / 362880
    rem = (
        w2 * w2 * w2 * w2 / 39916800
    )  # next term magnitude bound (alternating series, |w| < 1)
    return 2 * z * z * z * (ser + arb(0, 1) * rem.upper())


# ---------------- cell cover with bisection ----------------
class Cover:
    def __init__(self, name: str, depth: int = 24):
        self.name, self.depth, self.leaves, self.worst = name, depth, 0, math.inf

    def run(
        self,
        f: Callable[[Sequence[tuple[Fr, Fr]]], arb | None],
        box: Sequence[tuple[Fr, Fr]],
        d: int = 0,
    ) -> bool:
        """f(box) -> margin ball (must be > 0) or None (box irrelevant). Bisect the widest side (relative) on failure."""
        m = f(box)
        if m is None:
            self.leaves += 1
            return True
        if pos(m):
            self.leaves += 1
            self.worst = min(self.worst, lo(m))
            return True
        if d >= self.depth:
            print(
                f"  Fail: {self.name} box {[(float(p), float(q)) for p, q in box]} margin {m}",
                flush=True,
            )
            return False
        i = max(range(len(box)), key=lambda k: box[k][1] - box[k][0])
        p, q = box[i]
        mid = (p + q) / 2
        b1 = list(box)
        b2 = list(box)
        b1[i] = (p, mid)
        b2[i] = (mid, q)
        return self.run(f, b1, d + 1) and self.run(f, b2, d + 1)


def acells(n: int) -> list[tuple[Fr, Fr]]:
    return [(AMAX * i / n, AMAX * (i + 1) / n) for i in range(n)]


def over_a(
    name: str, f: Callable[[arb], arb], n: int = 17, extra: Sequence[tuple[Fr, Fr]] = ()
) -> tuple[bool, str]:
    """claim f(a, *vars) > 0 for all a in [0, .085] and vars in extra boxes"""
    cov = Cover(name)
    ok = all(
        cov.run(lambda b: f(*(iv(p, q) for p, q in b)), [c, *extra]) for c in acells(n)
    )
    return ok, f"{cov.leaves} leaves, min margin {cov.worst:.3g}"


# ============================ unit: scalars ============================
def unit_scalars() -> dict:
    res: dict[str, str] = {}
    fails = 0

    def claim(name: str, ok: bool, info: str = ""):
        nonlocal fails
        res[name] = ("PASS " if ok else "FAIL ") + info
        if not ok:
            fails += 1
            print(f"  Fail: {name} {info}", flush=True)

    def exact(name: str, x: arb):
        claim(name, pos(x), f"margin {lo(x):.4g}")

    def cl(name: str, f, n: int = 17, extra=()):
        ok, info = over_a(name, f, n, extra)
        claim(name, ok, info)

    one = Q(1)
    # --- sharp interior estimate
    cl(
        "I1 (1+z^3+3.003z(1-z^2))/(2(1-.0425^2/20)) < 1.21 on [0,1]",
        lambda a, z: (
            Q("1.21")
            - (1 + z**3 + Q("3.003") * z * (1 - z * z))
            / (2 * (1 - Q(".0425") ** 2 / 20))
        ),
        n=1,
        extra=[(Fr(0), Fr(1))],
    )
    exact(
        "I2 tan l <= 1.001 l for l <= .0425 (tan x/x increasing)",
        Q("1.001") - Q(".0425").tan() / Q(".0425"),
    )
    exact(
        "I3 1.21(.78)^2/(1-.0425^2/20) < .75",
        Q(".75") - Q("1.21") * Q(".78") ** 2 / (1 - Q(".0425") ** 2 / 20),
    )
    exact(
        "I4 3.003/(2(1-.0425^2/20)) < 1.51",
        Q("1.51") - Q("3.003") / (2 * (1 - Q(".0425") ** 2 / 20)),
    )
    exact(
        "I5 (h^2/60)*6/(1-h^2/20) < .001 at h=.0425",
        Q(".001") - Q(".0425") ** 2 / 60 * 6 / (1 - Q(".0425") ** 2 / 20),
    )
    # I6: x^2(.75+.755(1-x)/x)(1+.001(1-x)) <= .75 on [.78,1]: in w=1-x the polynomial is .75 + (negative coefficients) w^k
    w = [Fr(75, 100), Fr(0), Fr(0), Fr(0)]
    # (.75(1-w)^2 + .755(1-w)w)(1 + .001 w), expanded exactly
    P = [Fr(75, 100), -Fr(15, 10) + Fr(755, 1000), Fr(75, 100) - Fr(755, 1000)]
    prod = [Fr(0)] * 4
    for i, p in enumerate(P):
        prod[i] += p
        prod[i + 1] += p * Fr(1, 1000)
    claim(
        "I6 interior cubic <= .75 on [.78,1] (exact: all w-coefficients after .75 negative)",
        prod[0] == Fr(3, 4) and all(c < 0 for c in prod[1:]),
        str([float(c) for c in prod]),
    )
    del w
    # --- cut estimates (scaled: distances in units of a, charges in a^2 or a^3)
    cl("C1 slopes: tan(.225) > 2.64 a", lambda a: Q(".225").tan() - Q("2.64") * a)
    cl(
        "C2 tan z <= 1.003 z for z <= .085", lambda a: Q("1.003") - Tf(Q(2), a) / 1
    )  # T(2) = tan(a)/a
    cl(
        "C3 cut marginal at .396: max(1-cos d + tan((a+d)/2) sin d, c'(d))/a^2 < .36",
        lambda a: (
            Q(".36")
            - amax(
                kf(Q(".396"), a) + Tf(Q("1.396"), a) * jf(Q(".396"), a),
                2 * kf(Q(".396"), a),
            )
        ),
    )
    cl(
        "C4 opposite marginal c'(.604a)/a^2 > .364",
        lambda a: 2 * kf(Q(".604"), a) - Q(".364"),
    )
    cl(
        "C5 slack: 2.64 j(.32) > max(2k(.68), k(.68)+T(1.68) j(.68))",
        lambda a: (
            Q("2.64") * jf(Q(".32"), a)
            - amax(
                2 * kf(Q(".68"), a),
                kf(Q(".68"), a) + Tf(Q("1.68"), a) * jf(Q(".68"), a),
            )
        ),
    )
    cl(
        "C6 slack: 4.1 j(.25) > max(2k(.75), k(.75)+T(1.75) j(.75))",
        lambda a: (
            Q("4.1") * jf(Q(".25"), a)
            - amax(
                2 * kf(Q(".75"), a),
                kf(Q(".75"), a) + Tf(Q("1.75"), a) * jf(Q(".75"), a),
            )
        ),
    )
    exact(
        "C7 1 + 6(4.1)(.14)^2 + .56 < 2.68",
        Q("2.68") - 1 - 6 * Q("4.1") * Q(".14") ** 2 - Q(".56"),
    )
    claim(
        "C8 h < .14a: d < .32a strictly gives w > a - 2d > .36a, so h = a/2 - w < (1/2 - (1 - 2(.32)))a = .14a (exact)",
        Fr(1, 2) - (1 - 2 * Fr(32, 100)) == Fr(14, 100),
    )
    # full gap and anchor, TRUE functions: 12/a^3 * [c(ad)+c(a(1-d))] >= .9999 ; 12/a^3 [D_s(ad) + c(a(1-d))] > 2.68 at s=2.64a
    cl(
        "C9 full gap: 12[c(ax/2)*2]/(a^3 x^3) = 6 cratio(ax/2) >= .9999 (x in [0,1])",
        lambda a, x: 6 * cratio(a * x / 2) - Q(".9999"),
        extra=[(Fr(0), Fr(1))],
    )
    cl(
        "C10 anchor: 12[D_s(ad) + c(a(1-d))]/a^3 > 2.68 at s = 2.64a, d in [0,1]",
        lambda a, d: (
            12 * (cN(d, a) / 2 + Q("2.64") * kf(d, a) + cN(1 - d, a)) - Q("2.68")
        ),
        extra=[(Fr(0), Fr(1))],
    )
    # D_s(ad)/a^3 = (ad - sin ad)/a^3 + (s/a)(1 - cos ad)/a^2 = cN(d)/2 + (s/a) k(d)
    exact(
        "C11 R_*(.5) < .56",
        Q(".56") - (Q("3.018") * (Q(".25") + Q(".5") ** 4 / 4) - 2 * Q(".125")),
    )
    vs = (Q(".56") / Q("2.9997")).sqrt()
    fv = Q(".9999") * vs**3 - Q(".56") * vs
    exact(
        "C12 j=1: .9999(1+v*^3) - .56(1+v*) > .27",
        Q(".9999") + fv - Q(".56") - Q(".27"),
    )
    exact(
        "C13 j=2: .9999(2+v*^3) - .56(2+v*) > .70",
        2 * Q(".9999") + fv - 2 * Q(".56") - Q(".70"),
    )
    claim(
        "C14 j=0: .9999 - .56 >= .4399 (D <= 1; exact rational equality)",
        Fr("0.9999") - Fr("0.56") >= Fr("0.4399"),
    )
    exact(
        "C15 .27 + 2.68 - .9999 > 2.003 - .56 + .47",
        Q(".27") + Q("2.68") - Q(".9999") - (Q("2.003") - Q(".56") + Q(".47")),
    )
    exact(
        "C16 W >= 3: 2(2.68 - .9999) >= 2(2.003 - .56)",
        2 * (Q("2.68") - Q(".9999")) - 2 * (Q("2.003") - Q(".56")),
    )
    exact("C17 2 <= W < 3: 2.003 <= .75 * 2.68", Q(".75") * Q("2.68") - Q("2.003"))
    # v^3 - .75 v + .25 = (v+1)(v-.5)^2 exactly
    claim(
        "C18 v^3 - .75v + .25 = (v+1)(v-1/2)^2 (exact)",
        polymul([Fr(1), Fr(1)], polymul([Fr(-1, 2), Fr(1)], [Fr(-1, 2), Fr(1)]))
        == [Fr(1, 4), Fr(-3, 4), Fr(0), Fr(1)],
    )
    # --- exactness / Lipschitz
    cl(
        "L1 P continuity: 1 - cos a + tan a sin a <= 1.6 a^2 and c'(a) <= 1.6a^2 and tan^2 a <= 1.6 a^2",
        lambda a: (
            Q("1.6")
            - amax(
                amax(kf(one, a) + Tf(Q(2), a) * jf(one, a), 2 * kf(one, a)),
                Tf(Q(2), a) ** 2,
            )
        ),
    )
    exact(
        "L2 1/(1.027 tan .225) < 4.5 (dr/d|B|)",
        Q("4.5") - 1 / (Q("1.027") * Q(".225").tan()),
    )
    exact("L3 4.5/cos^2(.375) < 5.3", Q("5.3") - Q("4.5") / Q(".375").cos() ** 2)
    exact("L4 2 sin .375 < .74", Q(".74") - 2 * Q(".375").sin())
    exact(
        "L5 d|B| coefficient: 1 + (.006/1.027)(.043) <= 1.001 and .006/1.027 <= .006",
        amin(
            Q("1.001") - 1 - Q(".006") / Q("1.027") * Q(".043"),
            Q(".006") - Q(".006") / Q("1.027"),
        )
        + Q("1e-30"),
    )
    exact(
        "L6 d beta: .006/1.027 + .043/1.027 <= .05 and 1/1.027 <= 1",
        amin(Q(".05") - (Q(".006") + Q(".043")) / Q("1.027"), 1 - 1 / Q("1.027")),
    )
    Mc = Q(".74") + Q(".085") ** 2 * (Q("5.3") + Q("3.2") * Q("4.5"))
    exact(
        "L7 W coefficient: Mc*1.001 + .085^2*3.2*.05 <= .998",
        Q(".998") - Mc * Q("1.001") - Q(".085") ** 2 * Q("3.2") * Q(".05"),
    )
    exact(
        "L8 Delta coefficient: Mc*.006 + .085^2*3.2 <= .6",
        Q(".6") - Mc * Q(".006") - Q(".085") ** 2 * Q("3.2"),
    )
    cl("L9 S' >= cos(a/2) >= .999", lambda a: (a / 2).cos() - Q(".999"))
    cl(
        "L10 y_i + a < .9 (y_i <= b - 2 atan .436) and cos .9 > .6",
        lambda a: amin(
            Q(".9") - ((PI - a) / 2 - 2 * Q(".436").atan() + a), Q(".9").cos() - Q(".6")
        ),
    )
    # --- spacing / pressure constants
    cl(
        "P1 U > .75: k(.25) + 2.64 j(.25) > k(.75) + T(1) j(.75)",
        lambda a: (
            kf(Q(".25"), a)
            + Q("2.64") * jf(Q(".25"), a)
            - kf(Q(".75"), a)
            - Tf(one, a) * jf(Q(".75"), a)
        ),
    )
    exact(
        "P2 G <= 1.09: sqrt(1 + .43^2) < 1.09", Q("1.09") - (1 + Q(".43") ** 2).sqrt()
    )
    cl(
        "P3 numerator j(u) sec^2(ag/2)/2 <= .504 (u <= 1, g <= 2)",
        lambda a: Q(".504") - jf(one, a) / (2 * a.cos() ** 2),
    )
    cl(
        "P4 gamma .13: .504/(j(1-u)+j(u) + 2.64 cos(a(1-u)) + T(1) cos(au)) <= .13 (all u in [0,1]: u(g) can fall below U)",
        lambda a, u: (
            Q(".13")
            * (
                jf(1 - u, a)
                + jf(u, a)
                + Q("2.64") * (a * (1 - u)).cos()
                + Tf(one, a) * (a * u).cos()
            )
            - Q(".504")
        ),
        extra=[(Fr(0), Fr(1))],
    )
    cl(
        "P5 U > .9 gives s/a > 8: (k(.9) + T(1) j(.9) - k(.1))/j(.1) > 8",
        lambda a: (
            (kf(Q(".9"), a) + Tf(one, a) * jf(Q(".9"), a) - kf(Q(".1"), a))
            / jf(Q(".1"), a)
            - 8
        ),
    )
    cl(
        "P6 gamma .065: .504/(8 cos(a(1-u)) + j(u) + j(1-u)) <= .065 (all u in [0,1])",
        lambda a, u: (
            Q(".065") * (8 * (a * (1 - u)).cos() + jf(u, a) + jf(1 - u, a)) - Q(".504")
        ),
        extra=[(Fr(0), Fr(1))],
    )
    cl(
        "P7 c = .9993: k(u) >= .9993 u^2/2 (u <= 1) and 2+2cos(1.4a) > 3.985",
        lambda a, u: amin(
            kr(u, a) - Q(".9993") / 2, 2 + 2 * (Q("1.4") * a).cos() - Q("3.985")
        ),
        extra=[(Fr(0), Fr(1))],
    )
    cl(
        "P8 v0 > .42: k(.42) + T(1.09) j(.42) < 2k(.58)",
        lambda a: (
            2 * kf(Q(".58"), a) - kf(Q(".42"), a) - Tf(Q("1.09"), a) * jf(Q(".42"), a)
        ),
    )
    cl(
        "P9 v0 <= .5 side: k(.5) + T(G) j(.5) >= 2k(.5) (G >= 1)",
        lambda a: Tf(one, a) * jf(Q(".5"), a) - kf(Q(".5"), a),
    )
    exact("P10 U + v0 > G: .75 + .42 > 1.09", Q(".75") + Q(".42") - Q("1.09"))
    cl(
        "P11 second derivatives on [v0,.5]: 2 - .42 + T(1.09) < 2.14",
        lambda a: Q("2.14") - 2 + Q(".42") - Tf(Q("1.09"), a),
    )
    cl(
        "P12 relaxation for v: k(v) <= v^2/2, T(G) j(v) <= .501 G v (G <= 1.09), 2k(1-v) >= .999(1-v)^2",
        lambda a, x: amin(
            amin(Q(".501") - Tf(Q("1.09"), a) / Q("1.09"), Q(".501") - Tf(one, a)),
            kr(x, a) - Q(".4995"),
        ),
        extra=[(Fr(0), Fr(1))],
    )
    cl(
        "P13 deduction: M part j(x)+T(1)cos(ax) >= .998x + .498 (x in [.396,.604]) and 2j(y) >= 1.997y",
        lambda a, x: amin(
            jf(x, a) + Tf(one, a) * (a * x).cos() - Q(".998") * x - Q(".498"),
            2 * jf(x, a) - Q("1.997") * x,
        ),
        extra=[(Fr(396, 1000), Fr(1))],
    )
    exact(
        "P14 mixed diagonal: .998(.604) + .498 + 1.997(.396) >= 1.8 (and >= 1.72)",
        Q(".998") * Q(".604") + Q(".498") + Q("1.997") * Q(".396") - Q("1.8"),
    )
    exact(
        "P15 M-M diagonal .998 + .996 >= 1.8; A-A 1.997 >= 1.8",
        amin(Q(".998") + Q(".996") - Q("1.8"), Q("1.997") - Q("1.8")),
    )
    cl(
        "P16 H_g lower bound: 1 - (1.4a)^2/12 > .9988 via k(g) >= .9988 g^2/2 for g <= 1.4",
        lambda a, g: kr(g, a) - Q(".9988") / 2,
        extra=[(Fr(1), Fr(14, 10))],
    )
    exact(
        "P17 .252(1/3.985 - 1/4) < .0003 and |.9988 - 1 - .25| <= .252",
        amin(
            Q(".0003") - Q(".252") * (1 / Q("3.985") - Q(".25")),
            Q(".252") - (Q("1.25") - Q(".9988")),
        ),
    )
    # --- consequences
    cl(
        "Q1 .552 rule: k(.552)+T(1)j(.552) > max(2k(.448), k(.448)+T(1.448)j(.448))",
        lambda a: (
            kf(Q(".552"), a)
            + Tf(one, a) * jf(Q(".552"), a)
            - amax(
                2 * kf(Q(".448"), a),
                kf(Q(".448"), a) + Tf(Q("1.448"), a) * jf(Q(".448"), a),
            )
        ),
    )
    cl(
        "Q2 (k(1) - .552^2)/2 > .0965 (true k(1), denominator <= 2)",
        lambda a: (kf(one, a) - Q(".552") ** 2) / 2 - Q(".0965"),
    )
    exact(
        "Q3 (.9993 - 2(.552)^2)/4 > .0965",
        (Q(".9993") - 2 * Q(".552") ** 2) / 4 - Q(".0965"),
    )
    cl(
        "Q4 n>=4: (k(1.33) - (1+.604^2)/2)/2 > .0965",
        lambda a: (kf(Q("1.33"), a) - (1 + Q(".604") ** 2) / 2) / 2 - Q(".0965"),
    )
    cl(
        "Q5 (1 + a^2 .0965) T(1.33) < .67",
        lambda a: Q(".67") - (1 + a * a * Q(".0965")) * Tf(Q("1.33"), a),
    )
    cl(
        "Q6 price bound (sec a - 1)/a^2 < .51",
        lambda a: Q(".51") - kf(one, a) / a.cos(),  # (sec a - 1)/a^2 = k(1)/cos a
    )
    cl(
        "Q7 n=3: (1 + a^2 .51) T(1.604) < .82",
        lambda a: Q(".82") - (1 + a * a * Q(".51")) * Tf(Q("1.604"), a),
    )
    cl(
        "Q8 b bounds: j(1) sec^2(a)/2 <= .504 and .504 j(.604) <= .305",
        lambda a: amin(
            Q(".504") - jf(one, a) / (2 * a.cos() ** 2),
            Q(".305") - Q(".504") * jf(Q(".604"), a),
        ),
    )
    exact(
        "Q9 .504^2/3.5 + .305^2/1.8 < .9 - .67",
        Q(".9") - Q(".67") - Q(".504") ** 2 / Q("3.5") - Q(".305") ** 2 / Q("1.8"),
    )
    exact(
        "Q10 .504^2/3.5 + .305^2/1.8 + .82 < (1/1.8 + 1/3.5)^-1",
        1 / (1 / Q("1.8") + 1 / Q("3.5"))
        - Q(".504") ** 2 / Q("3.5")
        - Q(".305") ** 2 / Q("1.8")
        - Q(".82"),
    )
    cl(
        "Q11 anchor diagonal: 2.64 cos(.32a) + j(.32)... + 1.997(.68) >= 3.5 (and .998 version)",
        lambda a: amin(
            Q("2.64") * (Q(".32") * a).cos() + Q(".998") - Q("3.5"),
            Q("2.64") * a.cos() + Q(".998") - Q("3.5"),
        ),
    )
    cl(
        "Q12 internal diagonal >= 1.8 with M term j(x)+T(1)cos(ax) >= .89 at x >= .396",
        lambda a, x: jf(x, a) + Tf(one, a) * (a * x).cos() - Q(".89"),
        extra=[(Fr(396, 1000), Fr(604, 1000))],
    )
    # --- counts and pruning
    cl(
        "K1 k(g) >= .997 g^2/2 (g <= 1.604), 1 + cos(1.604a) > 1.99",
        lambda a, g: amin(
            kr(g, a) - Q(".997") / 2, 1 + (Q("1.604") * a).cos() - Q("1.99")
        ),
        extra=[(Fr(1), Fr(1604, 1000))],
    )
    cl(
        "K2 2k(l/2) >= .249 l^2",
        lambda a, l: kr(l / 2, a) / 2 - Q(".249"),  # 2k(l/2)/l^2 = kr(l/2)/2
        extra=[(Fr(0), Fr(1))],
    )
    exact(
        "K3 .249 * 1.99 * 2 >= .98 (pressure formula)",
        Q(".249") * Q("1.99") * 2 - Q(".98"),
    )
    # .997(1.5-.5l)^2 - (1+.604^2) + .98 l^2 > 0 on [0,1]: quadratic in l
    cl(
        "K4 .997(1.5-.5l)^2 > 1 + .604^2 - .98 l^2 on [0,1]",
        lambda a, l: (
            Q(".997") * (Q("1.5") - l / 2) ** 2 - 1 - Q(".604") ** 2 + Q(".98") * l * l
        ),
        n=1,
        extra=[(Fr(0), Fr(1))],
    )
    cl(
        "K5 H_1(U,.5) >= -.064: (k(1) - .5 - .125)/(1 + cos a) > -.064",
        lambda a: (kf(one, a) - Q(".625")) / (1 + a.cos()) + Q(".064"),
    )
    cl(
        "K6 dH/dg = (1 + a^2 H) T(g) >= .49 (H >= -.064, g >= 1)",
        lambda a: (1 - a * a * Q(".064")) * Tf(one, a) - Q(".49"),
    )
    exact("K7 .064^2/(2*.49) < .005", Q(".005") - Q(".064") ** 2 / (2 * Q(".49")))
    exact(
        "K8 2(1.07(.08)^2 + .005) < .024 < .9999/12",
        amin(
            Q(".024") - 2 * (Q("1.07") * Q(".08") ** 2 + Q(".005")),
            Q(".9999") / 12 - Q(".024"),
        ),
    )
    cl(
        "K9 pruning 1: v0 > .437 at G=1: k(.437)+T(1)j(.437) < 2k(.563)",
        lambda a: (
            2 * kf(Q(".563"), a) - kf(Q(".437"), a) - Tf(one, a) * jf(Q(".437"), a)
        ),
    )
    exact(
        "K10 2(1.07(.063)^2 + .064^2/(2*.49)) < .9999(.6)^3/12",
        Q(".9999") * Q(".6") ** 3 / 12
        - 2 * (Q("1.07") * Q(".063") ** 2 + Q(".064") ** 2 / (2 * Q(".49"))),
    )
    cl("K11 pruning 2: 2k(.26) > .064", lambda a: 2 * kf(Q(".26"), a) - Q(".064"))
    exact(
        "K12 1.25/.997 < 1.26 and 1.13^2 > 1.26",
        amin(Q("1.26") - Q("1.25") / Q(".997"), Q("1.13") ** 2 - Q("1.26")),
    )
    exact(
        "K13 Cauchy-Schwarz: sqrt(1.26(4 + 1/.98)) < 2.52",
        Q("2.52") - (Q("1.26") * (4 + 1 / Q(".98"))).sqrt(),
    )
    cl("K14 anchor marginal 2k(.68) > .46", lambda a: 2 * kf(Q(".68"), a) - Q(".46"))
    cl(
        "K15 free M price: (1 - .9993/2)/(1 + cos 2a) < .26 and k(1) >= .9993/2",
        lambda a: amin(
            Q(".26") - (1 - Q(".9993") / 2) / (1 + (2 * a).cos()),
            kf(one, a) - Q(".9993") / 2,
        ),
    )
    cl(
        "K16 count: short end-gap swap T(g) <= tan(a)/a = T(2) on g <= 2 (monotone)",
        lambda a: Tf(Q(2), a) - Tf(Q("1.999"), a),
    )
    # --- localization scalars
    cl(
        "Z1 |B_y| < .006: tan(a/2)(.087 + .047) < .006",
        lambda a: Q(".006") - (a / 2).sin() / (a / 2).cos() * (Q(".087") + Q(".047")),
    )
    exact(
        "Z2 tan(.375) < .436 (N_i = 1 smaller slope is s)", Q(".436") - Q(".375").tan()
    )
    return {"ok": fails == 0, "claims": res}


# ============================ unit: coverage ============================
def unit_coverage() -> dict:
    """Report statements that the other units do not reach (reconciled against
    the round-6 scripts constants.py and counts.py, see COVERAGE.md)."""
    res: dict[str, str] = {}
    fails = 0

    def claim(name: str, ok: bool, info: str = ""):
        nonlocal fails
        res[name] = ("PASS " if ok else "FAIL ") + info
        if not ok:
            fails += 1
            print(f"  Fail: {name} {info}", flush=True)

    def exact(name: str, x: arb):
        claim(name, pos(x), f"margin {lo(x):.4g}")

    def cl(name: str, f, n: int = 17, extra=()):
        ok, info = over_a(name, f, n, extra)
        claim(name, ok, info)

    # --- R_* estimate (report: cos g = cos a + cos(az) - 1, z in [0,1])
    # 1 - cos g = 2 sin^2(a/2) + 2 sin^2(az/2) <= a^2(1+z^2)/2 <= a^2 < 1 - cos 1, so g < 1;
    # on g <= 1, 1 - cos g >= g^2(1 - 1/12)/2, so g^2 <= 24 a^2/11 and g <= 1.5a since 24/11 < 9/4.
    exact("R1 a^2 < 1 - cos 1 (so g < 1)", 1 - one_cos() - Q(".085") ** 2)
    exact("R2 24/11 < 1.5^2 (so g <= 1.5a)", Q("2.25") - Q(24) / 11)
    cl(
        "R3 g <= 1.001 a sqrt(1+z^2): (1 - (1.5a)^2/12)^(-1/2) < 1.001",
        lambda a: Q("1.001") ** 2 * (1 - (Q("1.5") * a) ** 2 / 12) - 1,
    )
    cl(
        "R4 tan(g/2) <= 1.004 g/2 for g <= 1.5a: T(1.5)/.75 < 1.004",
        lambda a: Q("1.004") - Tf(Q("1.5"), a) / Q(".75"),
    )
    exact("R5 1.004(1.001) <= 1.006", Q("1.006") - Q("1.004") * Q("1.001"))
    # 12 * int_0^z w(1.006(1 + w^2/2) - w)/2 dw, with sin(aw) <= aw and sqrt(1+w^2) <= 1+w^2/2
    want = [Fr(0), Fr(0), Fr(3018, 1000), Fr(-2), Fr(3018, 4000)]
    # integrand 6 w (1.006 + .503 w^2 - w) = 6.036 w - 6 w^2 + 3.018 w^3; antiderivative:
    anti = [Fr(0), Fr(0), Fr(6036, 1000) / 2, Fr(-6) / 3, Fr(3018, 1000) / 4]
    claim("R6 R_*(z) = 12 int_0^z (integrand) = 3.018(z^2 + z^4/4) - 2z^3 (exact)", anti == want)
    # --- localisation constants the localize unit uses implicitly
    exact("X1 4.823 deg < .085 rad (ranges join)", Q(".085") - Q("4.823") * PI / 180)
    cl("X2 T(1) = tan(a/2)/a < .5005", lambda a: Q(".5005") - Tf(Q(1), a))
    cl("X3 tan(a/2) < .043", lambda a: Q(".043") - (a / 2).tan())
    cl("X4 cos(a/2) > .999", lambda a: (a / 2).cos() - Q(".999"))
    cl("X5 tan .225 > 2.64a (r > .225 gives s/a > 2.64)", lambda a: Q(".225").tan() - Q("2.64") * a)
    exact("X6 4.5/cos^2(.375) < 5.3 (tan r changes by <= 5.3M)", Q("5.3") - Q("4.5") / Q(".375").cos() ** 2)
    exact("X7 2 sin .375 < .74", Q(".74") - 2 * Q(".375").sin())
    # --- pressure and count constants
    exact("X8 .064^2/(2(.49)) < .005 (g adds <= .005 to E)", Q(".005") - Q(".064") ** 2 / (2 * Q(".49")))
    exact("X9 (1.25 - .997)/(2(1.99)) < .064", Q(".064") - (Q("1.25") - Q(".997")) / (2 * Q("1.99")))
    cl("X10 2k(.26) > .064 (short cuts < .26)", lambda a: 2 * kf(Q(".26"), a) - Q(".064"))
    cl("X11 2k(.68) > .46 (anchor marginal)", lambda a: 2 * kf(Q(".68"), a) - Q(".46"))
    cl("X12 2k(1) > .996", lambda a: 2 * kf(Q(1), a) - Q(".996"))
    exact("X13 1.61^2/2 < 1.31", Q("1.31") - Q("1.61") ** 2 / 2)
    exact("X14 2(1.07(.063)^2 + .005) < .0191", Q(".0191") - 2 * (Q("1.07") * Q(".063") ** 2 + Q(".005")))
    exact(
        "X15 position: .997(2)(.68)(.396) - .003 + .997(.396)^2 > .604^2",
        Q(".997") * 2 * Q(".68") * Q(".396") - Q(".003") + Q(".997") * Q(".396") ** 2 - Q(".604") ** 2,
    )
    return {"ok": fails == 0, "claims": res}


def one_cos() -> arb:
    return Q(1).cos()



# ============================ unit: localize ============================
def E_up(a0: Fr, a1: Fr, d: Fr) -> arb:
    """upper bound on the deficit bound E for a span 2d with d >= a, all a in [a0, a1] (report 'Error bound')."""
    A = iv(a0, a1)
    D = Q(d)
    cont = (
        D * A * A + 6 * A**3
    ) / 3  # m a^3 + e^3 = a^2 (d - e) + e^3 <= d a^2 + 6 a^3 for e in [a, 2a]
    if a0 == 0:
        return cont.upper()
    klo, khi = math.floor(d / a1), math.floor(d / a0)
    if khi - klo > 40:
        return cont.upper()
    best = None
    for k in range(klo, khi + 1):
        s0 = max(a0, d / (k + 1))
        s1 = min(a1, d / k) if k > 0 else a1
        if s0 > s1:
            continue
        Ak = iv(s0, s1)
        m = k - 1
        e = D - m * Ak
        val = ((m * Ak**3 + e**3) / 3).upper()
        best = val if best is None or val > best else best
    return best


def U_of(A: arb) -> arb:
    b = (PI - A) / 2
    C, S = (A / 2).sin(), (A / 2).cos()
    r = Q(".290") + Q(".305") * A
    X = 1 / (2 * r.cos())
    q = (X - C) / S
    y = b - 2 * q.atan()
    return 2 * (r.tan() + y - r + q)


def side_iv(a0: Fr, a1: Fr, t: Fr, y: Fr, weak: bool) -> tuple[arb, arb]:
    A = iv(a0, a1)
    C, S = (A / 2).sin(), (A / 2).cos()
    T, Y = Q(t), Q(y)
    E = E_up(a0, a1, (y - t) / 2)
    if weak:
        return Y - T + Y.cos() - E, 2 * T.sin() - Y.sin() - C * Y.cos()
    return Y - T + Y.cos() / S - E, 2 * T.sin() - Y.sin() - C * Y.cos() / S


def test_value(a0: Fr, a1: Fr, test: int, t: Fr, y1: Fr, y2: Fr) -> arb | None:
    """certified lower bound of (L) minus U over the test's region, or None if preconditions fail"""
    A = iv(a0, a1)
    S = (A / 2).cos()
    b_lo = (PI - Q(a1)) / 2
    if not (t > 0 and pos(S - 2 * Q(t).sin())):
        return None
    for y in (y1, y2):
        if not (pos(b_lo - Q(y)) and y - t >= 2 * a1):
            return None
    U = U_of(A)
    s1, s2 = side_iv(a0, a1, t, y1, False), side_iv(a0, a1, t, y2, False)
    if test == 1:
        w1, w2 = side_iv(a0, a1, t, y1, True), side_iv(a0, a1, t, y2, True)
        p1 = amin(w1[0], w1[0] + w1[1] * Q(".10"))
        p2 = amin(
            amin(w2[0], w2[0] + w2[1] * Q(".10")),
            amin(s2[0] + s2[1] * Q(".10"), s2[0] + s2[1] * Q("2.30")),
        )
        return p1 + p2 - U
    (g1, u), (g2, v) = s1, s2
    if test == 2:
        if y1 != y2 or not pos(-u) or not pos(S - 2 * Q(t).sin() + u):
            return None
        return g1 + g2 + u * Q("1.027") - U
    if test == 3:
        if y1 != y2 or not pos(u):
            return None
        return g1 + g2 + u * Q("1.074") - U
    if test == 4:
        if not pos(v - u):
            return None
        return g1 + g2 + u * Q(".479") + amin(v * Q(".548"), v * Q(".595")) - U
    if not pos(u - v):
        return None
    return g1 + g2 + u * Q(".566") + amin(v * Q(".461"), v * Q(".508")) - U


def float_obj(a: float, test: int, t, y1, y2):
    """vectorised float version of test_value for parameter search (numpy arrays)"""
    import numpy as np

    b = (math.pi - a) / 2
    C, S = math.sin(a / 2), math.cos(a / 2)
    r = 0.290 + 0.305 * a
    X = 1 / (2 * math.cos(r))
    q = (X - C) / S
    U = 2 * (math.tan(r) + b - 2 * math.atan(q) - r + q)

    def E(span):
        d = span / 2
        k = np.floor(d / a)
        e = d - (k - 1) * a
        return (
            (k - 1) * a**3 + np.minimum(e, 2 * a) ** 3
        ) / 3 + 1e-4 * a**2  # small safety for cell width

    def side(y, weak):
        Ev = E(y - t)
        if weak:
            return y - t + np.cos(y) - Ev, 2 * np.sin(t) - np.sin(y) - C * np.cos(y)
        return y - t + np.cos(y) / S - Ev, 2 * np.sin(t) - np.sin(y) - C * np.cos(y) / S

    bad = (
        (S - 2 * np.sin(t) <= 0)
        | (y1 >= b)
        | (y2 >= b)
        | (y1 - t < 2 * a)
        | (y2 - t < 2 * a)
    )
    g1, u = side(y1, False)
    g2, v = side(y2, False)
    if test == 1:
        w1, wu = side(y1, True)
        w2, wv = side(y2, True)
        val = np.minimum(w1, w1 + 0.1 * wu) + np.minimum(
            np.minimum(w2, w2 + 0.1 * wv), np.minimum(g2 + 0.1 * v, g2 + 2.3 * v)
        )
    elif test == 2:
        val = g1 + g2 + 1.027 * u
        bad |= (u >= 0) | (S - 2 * np.sin(t) + u < 0)
    elif test == 3:
        val = g1 + g2 + 1.074 * u
        bad |= u <= 0
    elif test == 4:
        val = g1 + g2 + 0.479 * u + np.minimum(0.548 * v, 0.595 * v)
        bad |= v <= u
    else:
        val = g1 + g2 + 0.566 * u + np.minimum(0.461 * v, 0.508 * v)
        bad |= u <= v
    return np.where(bad, -np.inf, val - U)


def choose(a: float, test: int) -> tuple[Fr, Fr, Fr] | None:
    import numpy as np

    b = (math.pi - a) / 2
    best, arg = -np.inf, None
    ts = np.linspace(0.18, 0.42, 49)
    if test in (2, 3):
        ys = np.linspace(0.45, min(0.85, b - 1e-6), 161)
        T, Y = np.meshgrid(ts, ys, indexing="ij")
        val = float_obj(a, test, T, Y, Y)
        i = np.unravel_index(np.argmax(val), val.shape)
        best, arg = val[i], (T[i], Y[i], Y[i])
    else:
        ys = np.linspace(0.45, min(0.85, b - 1e-6), 81)
        T, Y1, Y2 = np.meshgrid(ts, ys, ys, indexing="ij")
        val = float_obj(a, test, T, Y1, Y2)
        i = np.unravel_index(np.argmax(val), val.shape)
        best, arg = val[i], (T[i], Y1[i], Y2[i])
    if not best > 0:
        return None
    # local refinement
    t0, y10, y20 = arg
    for h in (0.002, 0.0005, 0.0001):
        g = np.linspace(-5 * h, 5 * h, 11)
        if test in (2, 3):
            T, Y = np.meshgrid(t0 + g, y10 + g, indexing="ij")
            val = float_obj(a, test, T, Y, Y)
            i = np.unravel_index(np.argmax(val), val.shape)
            t0, y10, y20 = T[i], Y[i], Y[i]
        else:
            T, Y1, Y2 = np.meshgrid(t0 + g, y10 + g, y20 + g, indexing="ij")
            val = float_obj(a, test, T, Y1, Y2)
            i = np.unravel_index(np.argmax(val), val.shape)
            t0, y10, y20 = T[i], Y1[i], Y2[i]
    rnd = lambda x: Fr(round(float(x) * 10**6), 10**6)
    return rnd(t0), rnd(y10), rnd(y20)


def loc_cell(a0: Fr, a1: Fr, test: int, depth: int = 0) -> tuple[bool, int, float]:
    am = float((a0 + a1) / 2)
    ch = choose(am, test)
    if ch is not None:
        m = test_value(a0, a1, test, *ch)
        if m is not None and pos(m):
            return True, 1, lo(m)
    if depth >= 14:
        print(
            f"  Fail: localize test {test} cell [{float(a0)}, {float(a1)}] choice {ch}",
            flush=True,
        )
        return False, 1, -1.0
    mid = (a0 + a1) / 2
    o1, n1, w1 = loc_cell(a0, mid, test, depth + 1)
    if not o1:
        return False, n1, w1
    o2, n2, w2 = loc_cell(mid, a1, test, depth + 1)
    return o2, n1 + n2, min(w1, w2)


def unit_localize() -> dict:
    out: dict[str, str] = {}
    ok_all = True

    # upper comparison path: q > 0, r < y < b, U < 2.30, X in the localization domain
    def comp(a):
        b = (PI - a) / 2
        C, S = (a / 2).sin(), (a / 2).cos()
        r = Q(".290") + Q(".305") * a
        X = 1 / (2 * r.cos())
        q = (X - C) / S
        y = b - 2 * q.atan()
        U = 2 * (r.tan() + y - r + q)
        ms = [
            q,
            y - r,
            b - y,
            Q("2.30") - U,
            X - Q(".479"),
            Q(".566") - X,
            2 * X - Q("1.027"),
            Q("1.074") - 2 * X,
        ]
        m = ms[0]
        for z in ms[1:]:
            m = amin(m, z)
        return m

    ok, info = over_a("upper comparison", comp, 85)
    out["comparison path valid, U < 2.30, X in domain"] = (
        "PASS " if ok else "FAIL "
    ) + info
    ok_all &= ok

    # consequences: .225 < r < .375, |beta| < .006, .436 < q_i < .57, L_i > 2a
    def conseq(a):
        b = (PI - a) / 2
        C, S = (a / 2).sin(), (a / 2).cos()
        Bmax = (Q("1.074") ** 2 + Q(".006") ** 2).sqrt()
        rmin, rmax = (1 / Q("1.027")).acos(), (1 / Bmax).acos()
        beta = (Q(".006") / Q("1.027")).atan()
        qmin, qmax = (Q(".479") - C) / S, (Q(".566") - C) / S
        L = b - 2 * qmax.atan() - rmax - beta - 2 * a
        ms = [
            rmin - Q(".225"),
            Q(".375") - rmax,
            Q(".006") - beta,
            qmin - Q(".436"),
            Q(".57") - qmax,
            L,
        ]
        m = ms[0]
        for z in ms[1:]:
            m = amin(m, z)
        return m

    ok, info = over_a("localization consequences", conseq, 85)
    out["consequences r, beta, q_i, L_i > 2a"] = ("PASS " if ok else "FAIL ") + info
    ok_all &= ok
    n = 340
    for test in range(1, 6):
        t0 = time.time()
        leaves, worst, ok = 0, math.inf, True
        for c in acells(n):
            o, nl, w = loc_cell(c[0], c[1], test)
            leaves += nl
            worst = min(worst, w)
            if not o:
                ok = False
                break
        out[f"test {test}"] = (
            f"{'PASS' if ok else 'FAIL'} {leaves} cells, min margin {worst:.3g} ({time.time() - t0:.0f}s)"
        )
        print(f"  localize test {test}: {out[f'test {test}']}", flush=True)
        ok_all &= ok
    return {"ok": ok_all, "claims": out}


# ============================ unit: charges ============================
S5005 = Q(".5005").sqrt()


def N_(x: arb, h: arb) -> arb:
    l = amin((1 - x) / 2, S5005 * h)
    l = amax(l, Q(0))
    return 2 * (h**3 + Q("3.003") * l * h * h - 2 * l**3)


def Rstar(z: arb) -> arb:
    return Q("3.018") * (z * z + z**4 / 4) - 2 * z**3


def K_(x: arb) -> arb:
    h = amin(x / 2, Q(".396"))
    return 4 * h**3 + N_(x, x - h)


def J_(x: arb) -> arb:
    h = Q(".35") * x
    return 4 * h**3 + N_(x, x - h) + Rstar(h)


VSTAR = (Q(".56") / Q("2.9997")).sqrt()


def M_(z: arb) -> arb:
    v = amax(z - 1, VSTAR)
    return amin(Q(".70"), Q(".9999") * (1 + v**3) - Q(".56") * (1 + v))


def unit_charges() -> dict:
    out: dict[str, str] = {}
    ok_all = True

    def one_var(name, f, box=(Fr(0), Fr(1))):
        nonlocal ok_all
        cov = Cover(name, depth=30)
        ok = cov.run(lambda b: f(iv(*b[0])), [box])
        out[name] = (
            f"{'PASS' if ok else 'FAIL'} {cov.leaves} leaves, min margin {cov.worst:.3g}"
        )
        ok_all &= ok

    # N(x,h) <= 2h^3 max_{0<=s<=sqrt(.5005)} (1 + 3.003 s - 2 s^3) = 2h^3 (1 + 3.003 s* - 2 s*^3), s* = sqrt(.5005)
    ncap = 2 * (1 + Q("3.003") * S5005 - 2 * S5005**3)
    out["N(x,h) <= 4.84 h^3 (cubic in l maximal at l = sqrt(.5005) h)"] = (
        "PASS" if pos(Q("4.84") - ncap) else "FAIL"
    )
    ok_all &= pos(Q("4.84") - ncap)
    # small x: 2N(x,x/2) <= 2(4.84)(x/2)^3 = 1.21 x^3 <= .56 x when x^2 <= 1/64
    out["N: x <= 1/8 closes: 1.21/64 < .56"] = (
        "PASS" if pos(Q(".56") - Q("1.21") / 64) else "FAIL"
    )
    ok_all &= pos(Q(".56") - Q("1.21") / 64)
    one_var(
        "N: both close neighbours, 2N(x,x/2) <= .56x on [1/8,1]",
        lambda x: Q(".56") * x - 2 * N_(x, x / 2),
        box=(Fr(1, 8), Fr(1)),
    )
    # boundary extreme: N(x,x) <= 2x^3 + 6.006 l x^2 <= 2x^3 + 3.003 x^2 (1-x) (drop -4l^3, l <= (1-x)/2): exact.
    # then 2x^3 + 3.003 x^2(1-x) <= 2.003 x  <=>  2.003 - 3.003 x + 1.003 x^2 - ... : divide by x
    one_var(
        "N: boundary extreme, 2x^2 + 3.003 x(1-x) <= 2.003 (x in [0,1])",
        lambda x: Q("2.003") - 2 * x * x - Q("3.003") * x * (1 - x),
    )
    one_var("J(x) <= .56x + .47", lambda x: Q(".56") * x + Q(".47") - J_(x))

    def B(box):
        (d0, d1), (e0, e1) = box
        if d1 < e0:
            return None  # wholly d < e
        d, e = iv(d0, d1), iv(e0, e1)
        return M_(d + e) - (K_(d) + J_(e) - Q(".56") * (d + e))

    cov = Cover("(B)", depth=40)
    ok = all(
        cov.run(B, [(Fr(i, 16), Fr(i + 1, 16)), (Fr(k, 16), Fr(k + 1, 16))])
        for i in range(16)
        for k in range(16)
    )
    out["(B) K(d)+J(e)-.56(d+e) <= M(d+e), 1 >= d >= e >= 0"] = (
        f"{'PASS' if ok else 'FAIL'} {cov.leaves} leaves, min margin {cov.worst:.3g}"
    )
    ok_all &= ok
    return {"ok": ok_all, "claims": out}


# ============================ unit: pressure ============================
def unit_pressure() -> dict:
    c, kap = Q(".9993"), Q("3.985") * Q(".0965")

    def F(box):
        (u0, u1), (v0, v1) = box
        U, V = iv(u0, u1), iv(v0, v1)
        gam = Q(".065") if u0 > Fr(9, 10) else Q(".13")
        Glo = amax(Q(1), (Q(u0) ** 2 + Q(".43") ** 2).sqrt())
        Ghi = amax(Q(1), (Q(u1) ** 2 + Q(".43") ** 2).sqrt())
        G = Glo.lower().union(Ghi.upper())
        Bq = 2 * G + 2 * c * gam * U
        C0 = G * G - c * (U * U + V * V) - kap
        if not pos(-C0):
            return Q(-1)
        y = -2 * C0 / (Bq + (Bq * Bq - 4 * C0).sqrt())
        beta = Q(".501") * G + Q("1.998")
        v = 2 * Q(".999") / (beta + (beta * beta - 4 * Q(".499") * Q(".999")).sqrt())
        h = (Q(".9988") * G * G - U * U - Q(".25")) / 4 - Q(".0003")
        g = G + y
        rhs_pos = (Q(".9988") * g * g - U * U - Q(".25")) / 4 - Q(".0003")
        main = (
            h * y
            + Q(".9988") * (G * y * y / 4 + y**3 / 12)
            + Q(".86") * (V - Q(".5")) ** 2
            - Q("1.07") * (Q(".5") - v) ** 2
        )
        ms = [y, Q("1.4") - g, U + Q(".5") - g, rhs_pos, Q(".5") - v, main]
        m = ms[0]
        for z in ms[1:]:
            m = amin(m, z)
        return m

    cov = Cover("pressure", depth=30)
    ok = all(
        cov.run(
            F,
            [
                (Fr(75, 100) + Fr(i, 40), Fr(75, 100) + Fr(i + 1, 40)),
                (
                    Fr(396, 1000) + Fr(k * 208, 8000),
                    Fr(396, 1000) + Fr((k + 1) * 208, 8000),
                ),
            ],
        )
        for i in range(10)
        for k in range(8)
    )
    return {
        "ok": ok,
        "claims": {
            "pressure y-root, G+y bounds, positivity at G+y, main inequality": f"{'PASS' if ok else 'FAIL'} {cov.leaves} leaves, min margin {cov.worst:.3g}"
        },
    }


# ============================ unit: counts ============================
U0MM_MIN = 17  # report: U0_mm >= 2/(s m^2) > 17 on [.5135, .537]


def unit_counts() -> dict:
    """five-count bound: checks the displayed derivative bounds on the localization domain by forward differentiation
    with arb_series in each variable (independent of the report's closed forms)."""
    from flint import arb_series

    out: dict[str, str] = {}
    ok_all = True
    ctx.cap = 3

    def U0_aT(m, z, a):
        b = (PI - a) / 2
        C, S = (a / 2).sin(), (a / 2).cos()
        h = C / S
        s = (4 * (m * m + h * h * z * z) - 1).sqrt()  # s^2 = D^2 - 1, D = 2 sqrt(m^2 + h^2 z^2)
        r = s.atan()
        beta = -(h * z / m).atan()
        X1, X2 = m + z, m - z
        q1, q2 = (X1 - C) / S, (X2 - C) / S
        y1, y2 = b - 2 * q1.atan(), b - 2 * q2.atan()
        U0 = 2 * (s - r) + q1 + q2 + y1 + y2
        aT1, aT2 = y1 - r - beta, y2 - r + beta
        return U0, aT1, aT2, s

    def ders(m, z, a, var):
        """first and second derivatives in var ('m' or 'z') of (U0, aT1, aT2, s) at ball (m,z)"""
        if var == "m":
            M = arb_series([m, 1])
            vals = U0_aT(M, arb_series([z]), arb_series([a]))
        else:
            Z = arb_series([z, 1])
            vals = U0_aT(arb_series([m]), Z, arb_series([a]))
        return [(v.coeffs() + [arb(0)] * 3)[:3] for v in vals]

    def box_fn(name, f):
        nonlocal ok_all
        cov = Cover(name, depth=22)
        ok = all(
            cov.run(
                lambda b: f(*(iv(p, q) for p, q in b)),
                [
                    c,
                    (Fr(5135, 10000), Fr(537, 1000)),
                    (Fr(-435, 10000), Fr(435, 10000)),
                ],
            )
            for c in acells(4)
        )
        out[name] = (
            f"{'PASS' if ok else 'FAIL'} {cov.leaves} leaves, min margin {cov.worst:.3g}"
        )
        ok_all &= ok

    # derivative bounds |d(aT_i)/dm| < 10.5, |d(aT_i)/dz| < 1.8, |ds/dm| < 9.6, |ds/dz| < .002
    def dT(a, m, z):
        dm = ders(m, z, a, "m")
        dz = ders(m, z, a, "z")
        ms = [
            Q("10.5") - abs(dm[1][1]),
            Q("10.5") - abs(dm[2][1]),
            Q("1.8") - abs(dz[1][1]),
            Q("1.8") - abs(dz[2][1]),
            Q("9.6") - abs(dm[3][1]),
            Q(".002") - abs(dz[3][1]),
        ]
        r = ms[0]
        for x in ms[1:]:
            r = amin(r, x)
        return r

    box_fn("|d aT_i/dm| < 10.5, |d aT_i/dz| < 1.8, |ds/dm| < 9.6, |ds/dz| < .002", dT)

    # U0_z = z * coef with coef > 2.14 ; |U0_mz| < 4 ; U0_mm >= 17 ; signs of U0_m at z=0 endpoints
    def dU(a, m, z):
        # U0 is even in z (z -> -z swaps the sides), so U0_z(m,0) = 0 and U0_z = z * int_0^1 U0_zz(m,tz) dt;
        # a lower bound on U0_zz over the box bounds the coefficient of z from below.
        dz = ders(m, z, a, "z")
        return 2 * dz[0][2] - Q("2.14")

    box_fn("U0_zz > 2.14 (so U0_z = z * coef with coef > 2.14)", dU)

    def mm(a, m):
        # by hand: at z = 0, U0_m = 2s/m + 2 phi(q)/S with phi(q) = (q^2-1)/(q^2+1), s = sqrt(4m^2-1), q = (m-C)/S,
        # so U0_mm = 2/(s m^2) + 8q/(S^2 (1+q^2)^2); cross-checked against the series value at the box centre below
        C, S = (a / 2).sin(), (a / 2).cos()
        s = (4 * m * m - 1).sqrt()
        q = (m - C) / S
        return 2 / (s * m * m) + 8 * q / (S * S * (1 + q * q) ** 2)

    cov = Cover("U0_mm", depth=22)
    ok = all(
        cov.run(
            lambda b: mm(iv(*b[0]), iv(*b[1])) - U0MM_MIN, [c, (Fr(5135, 10000), Fr(537, 1000))]
        )
        for c in acells(4)
    )
    out["U0_mm(m, 0) > 17 on [.5135,.537]"] = (
        f"{'PASS' if ok else 'FAIL'} {cov.leaves} leaves, min margin {cov.worst:.3g}"
    )
    ok_all &= ok

    def sgn(a, m, sign):
        dm = ders(m, Q(0), a, "m")
        return sign * dm[0][1]

    for mv, sg, nm in (
        (Fr(5135, 10000), -1, "U0_m(.5135, 0) < 0"),
        (Fr(537, 1000), 1, "U0_m(.537, 0) > 0"),
    ):
        cov = Cover(nm)
        ok = all(cov.run(lambda b: sgn(iv(*b[0]), Q(mv), sg), [c]) for c in acells(17))
        out[nm] = (
            f"{'PASS' if ok else 'FAIL'} {cov.leaves} leaves, min margin {cov.worst:.3g}"
        )
        ok_all &= ok

    # mixed derivative |U0_mz| < 4: U0_mz = d/dz (U0_m); U0_m computed by m-series, then its z-variation by z-series
    def mixed(a, m, z):
        # by hand: U0_z = 8 h^2 z s/D^2 + (phi(q1) - phi(q2))/S with D^2 = 1 + s^2, s_m = 4m/s, phi' = 4q/(1+q^2)^2:
        # U0_mz = 32 h^2 z m (1 - s^2)/(s D^4) + (4/S^2)[q1/(1+q1^2)^2 - q2/(1+q2^2)^2]
        C, S = (a / 2).sin(), (a / 2).cos()
        h = C / S
        s2 = 4 * (m * m + h * h * z * z) - 1
        s = s2.sqrt()
        D2 = 1 + s2
        q1, q2 = (m + z - C) / S, (m - z - C) / S
        co = 32 * h * h * z * m * (1 - s2) / (s * D2 * D2) + 4 / (S * S) * (q1 / (1 + q1 * q1) ** 2 - q2 / (1 + q2 * q2) ** 2)
        return Q(4) - abs(co)

    # consistency of the hand formulas with the series derivatives at sample points (not part of the proof)
    for av, mv, zv in ((Q(".05"), Q(".52"), Q(".02")), (Q(".085"), Q(".53"), Q("-.04"))):
        f0 = lambda M, Z: U0_aT(M, Z, arb_series([av]))[0]
        e = arb_series([Q(0), 1])
        num = ((f0(arb_series([mv]) + e, arb_series([zv]) + e) - f0(arb_series([mv]) + e, arb_series([zv])) - f0(arb_series([mv]), arb_series([zv]) + e)).coeffs() + [arb(0)] * 3)[2]
        assert abs(float((Q(4) - mixed(av, mv, zv)).mid()) - abs(float(num.mid()))) < 1e-9, "U0_mz hand formula disagrees with series"
        mmv = 2 * (ders(mv, Q(0), av, "m")[0][2])
        assert abs(float((mm(av, mv) - mmv).mid())) < 1e-9, "U0_mm hand formula disagrees with series"

    box_fn("|U0_mz| < 4", mixed)
    # closing arithmetic of the five-count bound (as displayed)
    fin = [
        (
            "2(1.52)(10.5) + .104(9.6 + 1/.999) < 33.1",
            Q("33.1")
            - 2 * Q("1.52") * Q("10.5")
            - Q(".104") * (Q("9.6") + 1 / Q(".999")),
        ),
        (
            "2(1.52)(1.8) + .104(.002 + 1/.999) < 2.14(2.62)",
            Q("2.14") * Q("2.62")
            - 2 * Q("1.52") * Q("1.8")
            - Q(".104") * (Q(".002") + 1 / Q(".999")),
        ),
        ("33.1 + 4(2.62) < 17(2.62)", 17 * Q("2.62") - Q("33.1") - 4 * Q("2.62")),
        ("2.62(10.5 + 1.8) < 33", Q(33) - Q("2.62") * (Q("10.5") + Q("1.8"))),
        ("(2*33*.085 + 3)/2 < 5", 5 - (2 * 33 * Q(".085") + 3) / 2),
    ]
    for nm, x in fin:
        out[nm] = "PASS" if pos(x) else "FAIL"
        ok_all &= pos(x)
    return {"ok": ok_all, "claims": out}


UNITS = {
    "scalars": unit_scalars,
    "localize": unit_localize,
    "charges": unit_charges,
    "pressure": unit_pressure,
    "counts": unit_counts,
    "coverage": unit_coverage,
}


def main(argv: list[str]) -> int:
    fresh = "--fresh" in argv  # mutation runs: ignore and never write the progress file
    import hashlib

    fp = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()[:16]
    prog = json.loads(PROG.read_text()) if PROG.exists() and not fresh else {}
    if prog.get("_source") != fp:
        prog = {"_source": fp}  # checker changed: every earlier result is void
    if "--status" in argv:
        for u in UNITS:
            st = prog.get(u)
            print(
                f"{u:9s} {'not run' if st is None else ('PASS' if st['ok'] else 'FAIL')}"
            )
            if st:
                for k, v in st["claims"].items():
                    if not v.startswith("PASS"):
                        print(f"    {k}: {v}")
        return 0
    redo = set(argv[argv.index("--redo") + 1 :]) if "--redo" in argv else set()
    only = [u for u in UNITS if u in (redo or argv)] or list(UNITS)
    for u in only:
        if u in prog and u not in redo:
            print(f"{u}: done earlier ({'PASS' if prog[u]['ok'] else 'FAIL'})")
            continue
        t0 = time.time()
        print(f"{u}: running", flush=True)
        r = UNITS[u]()
        r["seconds"] = round(time.time() - t0)
        prog[u] = r
        if not fresh:
            PROG.write_text(json.dumps(prog, indent=1))
        print(f"{u}: {'PASS' if r['ok'] else 'FAIL'} ({r['seconds']}s)", flush=True)
        for k, v in r["claims"].items():
            print(f"    {k}: {v}")
    bad = [u for u in UNITS if u in prog and not prog[u]["ok"]]
    done = [u for u in UNITS if u in prog]
    print(
        "ALL CERTIFIED"
        if len(done) == len(UNITS) and not bad
        else f"done {len(done)}/{len(UNITS)}, failing {bad}"
    )
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
