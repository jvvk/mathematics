"""Claude: RT4 high.md, early-order arrays re-derived from the rotated normals (engine2.build), own code.
Tests (report): h at u = 0, p at the mirror of 0, W1 sqrt(1+f^2) at the mirror of pi + atan f, U sqrt(1+g^2) at
pi + atan g (mirror of a test at u = the mirrored system at -u). Report left array (unscaled normals P0 = (1,k),
Q0 = (-1,r), N0 = (0,-R), the same as engine2's):
  angles atan f | t | pi/2 - t | pi/2 + t - atan g | pi - t + atan f | pi
  rows   W1 A_f | h(1,r) | p(1,k) | U B_g | W1 C_f | down,   A_x = R(x,1), B_x = (1+kx, x-k), C_x = (1-rx, -r-x)
(W1 = w + z splits into the late / early slots at atan f); the right array interchanges f,g; w,u; z,v; h,p; W1,U.
Checks every engine element against these rows to 1e-40 at several (k, f, g), and the down totals."""

from flint import arb, ctx
from mpmath import mpf

import engine2 as E

ctx.prec = 200


def report_rows(k, f, g, side):
    r = 1 / k
    R = k + r
    t = k.atan()
    A = lambda x: (R * x, R)
    B = lambda x: (1 + k * x, x - k)
    C = lambda x: (1 - r * x, -r - x)
    if side == "R":
        f, g = g, f
    # (angle, tag of the test, vector per unit test mass)
    tl, tr = ("W", "U") if side == "L" else ("U", "W")
    hh, pp = ("h", "p") if side == "L" else ("p", "h")
    return [
        (f.atan(), tl, A(f)),
        (t, hh, (1, r)),
        (E.PI / 2 - t, pp, (1, k)),
        (E.PI / 2 + t - g.atan(), tr, B(g)),
        (E.PI - t + f.atan(), tl, C(f)),
    ]


def engine_rows(k, f, g):
    """per test tag: elements (side, phi, vec) per unit report mass, and its down share."""
    out = {}
    tests = {
        "h": (lambda kk: arb(0), lambda kk: arb(1), False),
        "p": (lambda kk: arb(0), lambda kk: arb(1), True),
        "W": (lambda kk: -(E.PI + f.atan()), lambda kk: (1 + f * f).sqrt(), True),
        "U": (lambda kk: E.PI + g.atan(), lambda kk: (1 + g * g).sqrt(), False),
    }
    for tag, (uf, mf, mir) in tests.items():
        L, R, W = E.build(
            k, k, [(uf, mf, tag, (), mir)], [], arb(0), {"L": [], "R": []}
        )
        down = sum((-e.vec[1] for e in R if "down" in e.tags), arb(0))
        els = [(e.side, e.phi_lo, e.vec) for e in L + R if "down" not in e.tags]
        out[tag] = (els, down)
    return out


def compare(kv, fv, gv):
    k, f, g = arb(str(kv)), arb(str(fv)), arb(str(gv))
    eng = engine_rows(k, f, g)
    bad = []
    used = set()
    for side in ("L", "R"):
        for ang, tag, vec in report_rows(k, f, g, side):
            # engine atom mass sqrt(1+x^2) for W, U: its vector is the report row per unit W1, U
            scale = arb(1)
            hits = [
                i
                for i, (s, ph, v) in enumerate(eng[tag][0])
                if s == side and abs(float((ph - ang).mid())) < 1e-30
            ]
            if len(hits) != 1:
                bad.append(("missing", side, tag, float(ang.mid())))
                continue
            s, ph, v = eng[tag][0][hits[0]]
            used.add((tag, hits[0]))
            dx = v[0] * scale - vec[0]
            dy = v[1] * scale - vec[1]
            if not (abs(float(dx.mid())) < 1e-40 and abs(float(dy.mid())) < 1e-40):
                bad.append(("vector", side, tag, float(dx.mid()), float(dy.mid())))
    extra = [
        (tag, i) for tag in eng for i in range(len(eng[tag][0])) if (tag, i) not in used
    ]
    if extra:
        bad.append(("extra elements", extra))
    # down: total vertical of the four tests = R (h + p) in report units for unit h, p (W, U give no down)
    downs = {tag: float(eng[tag][1].mid()) for tag in eng}
    R = k + 1 / k
    if (
        abs(downs["h"] - float(R.mid())) > 1e-30
        or abs(downs["p"] - float(R.mid())) > 1e-30
        or abs(downs["W"]) > 1e-30
        or abs(downs["U"]) > 1e-30
    ):
        bad.append(("down", downs))
    return bad


if __name__ == "__main__":
    for kv, fv, gv in (
        ("0.70", "0.05", "0.12"),
        ("0.85", "0.0", "0.174"),
        ("0.95", "0.11", "0.115"),
        ("0.663", "0.012", "0.174"),
    ):
        print(kv, fv, gv, compare(mpf(kv), mpf(fv), mpf(gv)) or "match")
