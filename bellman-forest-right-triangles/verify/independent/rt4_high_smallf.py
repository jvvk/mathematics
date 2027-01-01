"""Claude: RT4 high.md, the two small-f strips skipped by cert.py, own code.
Strip "C": .661 <= k <= .714, 0 <= f <= .012, case C (right t late, U = 0); a, b from P (M^2 = 1 + a^2),
  h = .139 - .98(k - .661), p = 1/2 + f - h, W1 = 1/2 - f, w = [k/2 + h(r-k) + a/2]/R - .48 f, T = (a+k)/2 + .85 f.
  Bound 1/M = P.
Strip "Z": .960 <= k <= .970, 0 <= f <= .012, h = U = 0, a = k/3, p0 = 4k/(3R), p = p0 - f, w = p0/2 - .55 f,
  W1 = 1 - p, T = 2a + 1.1 f; right intervals unrestricted. Bound 1/M = Z (M^2 = 1 + k^2/9).
Both: z = W1 - w, mass = h + p + W1 sqrt(1+f^2) >= h + p + W1 = 1, so |S| <= M on every permitted interval gives
length >= 1/M. Full 7-slot lists (rt4_high_local.lists layout) with the zero slots kept.
Per interval, in sympy: d = |S|^2 - M^2 as a polynomial in f. If d(k, 0) = 0 identically (proved by simplify), the
interval touches equality and d = f Q exactly: certify Q < 0 on (k, f) boxes. Otherwise certify d < 0 on boxes.
Also: masses >= 0 and angular order of the nonzero slots, on boxes.
Controls: the norm bound M^2 x .999 (strict intervals) and the strip C slope .98 -> .5 must fail somewhere."""

import json
import sys

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, ctx
from mpmath import mpf

from boxes import ball

ctx.prec = 160
k, f = sp.symbols("k f", positive=True)
SQ = [{"sqrt": lambda v: v.sqrt()}]


def strip(name, hslope=sp.Rational(98, 100)):
    r = 1 / k
    R = k + r
    if name == "C2":
        # Claude's repair of strip C: same f = 0 measure, f-slopes from a first-order LP (all touching intervals
        # strictly inside to first order, margin .03); mass lower bound h + p + W1 = 1 - .03 f
        a = (sp.sqrt(4 * R**2 - 9) - R) / 3
        h0 = sp.Rational(139, 1000) - hslope * (k - sp.Rational(661, 1000))
        h = h0 - sp.Rational(3, 100) * f
        p = sp.Rational(1, 2) - h0 + sp.Rational(9, 100) * f
        W1 = sp.Rational(1, 2) - sp.Rational(9, 100) * f
        w = (k / 2 + h0 * (r - k) + a / 2) / R + sp.Rational(9, 100) * f
        T = (a + k) / 2 - sp.Rational(9, 100) * f
    elif name == "C":
        a = (sp.sqrt(4 * R**2 - 9) - R) / 3
        h = sp.Rational(139, 1000) - hslope * (k - sp.Rational(661, 1000))
        p = sp.Rational(1, 2) + f - h
        W1 = sp.Rational(1, 2) - f
        w = (k / 2 + h * (r - k) + a / 2) / R - sp.Rational(48, 100) * f
        T = (a + k) / 2 + sp.Rational(85, 100) * f
    else:
        a = k / 3
        p0 = 4 * k / (3 * R)
        h = sp.Integer(0)
        p = p0 - f
        w = p0 / 2 - sp.Rational(55, 100) * f
        W1 = 1 - p
        T = 2 * a + sp.Rational(11, 10) * f
    z = W1 - w
    U = sp.Integer(0)
    A = lambda x: (R * x, R)
    B = lambda x: (1 + k * x, x - k)
    C = lambda x: (1 - r * x, -r - x)
    sc = lambda c, v: (c * v[0], c * v[1])
    g = sp.Symbol("g")  # U = 0: g never enters a nonzero slot
    L = [
        sc(w, A(f)),
        sc(z, A(f)),
        sc(h, (1, r)),
        sc(p, (1, k)),
        sc(U, B(g)),
        sc(W1, C(f)),
        (0, -T),
    ]
    Rl = [
        sc(0, A(g)),
        sc(0, A(g)),
        sc(p, (1, r)),
        sc(h, (1, k)),
        sc(W1, B(f)),
        sc(U, C(g)),
        (0, -(R * (h + p) - T)),
    ]
    masses = dict(h=h, p=p, w=w, z=z, W1=W1)
    # |S| <= M * mlb with mlb = h + p + W1 <= mass (sqrt(1+f^2) >= 1, U = 0) gives length >= 1/M
    return dict(L=L, R=Rl, M2=1 + a**2, masses=masses, a=a, mlb=h + p + W1)


def permitted(name, side, i, j):
    hd = j == 6
    name = "C" if name == "C2" else name
    if name == "Z" and side == "R":
        return True
    if not hd:
        return not (i == 0 or (name == "C" and side == "R" and i <= 2))
    return i <= 1 or (name == "C" and side == "R")


def classify(name, hslope=sp.Rational(98, 100), m2scale=1):
    st = strip(name, hslope)
    fams = []
    for side in ("L", "R"):
        lst = st[side]
        for i in range(7):
            for j in range(i, 7):
                if not permitted(name, side, i, j):
                    continue
                X = sum((v[0] for v in lst[i : j + 1]), sp.Integer(0))
                Y = sum((v[1] for v in lst[i : j + 1]), sp.Integer(0))
                if sp.simplify(X) == 0 and sp.simplify(Y) == 0:
                    continue  # empty (zero slots only)
                d = sp.expand(X**2 + Y**2 - st["M2"] * m2scale * st["mlb"] ** 2)
                d0 = d.subs(f, 0)
                touch = sp.simplify(sp.radsimp(d0)) == 0
                if touch:
                    Q = sp.expand(sp.cancel(sp.together(d / f)))
                    assert sp.simplify(sp.expand(Q * f - d)) == 0
                    fams.append(
                        (side, i, j, "touch", sp.lambdify((k, f), Q, modules=SQ))
                    )
                else:
                    fams.append(
                        (side, i, j, "strict", sp.lambdify((k, f), d, modules=SQ))
                    )
    ms = {n: sp.lambdify((k, f), e, modules=SQ) for n, e in st["masses"].items()}
    return fams, ms


def box_ok(name, fams, ms, k0, k1, f0, f1):
    kb, fb = ball(k0, k1), ball(f0, f1)
    for n, fn in ms.items():
        if not (fn(kb, fb) >= 0):
            return f"mass {n}"
    t = kb.atan()
    PI = arb.pi()
    # nonzero slots: left atan f, t, pi/2 - t, pi - t + atan f; right t, pi/2 + t - atan f
    seq = [fb.atan(), t, PI / 2 - t, PI - t + fb.atan(), PI]
    if not all(seq[i + 1] - seq[i] > 0 for i in range(4)):
        return "order L"
    if not (PI / 2 + t - fb.atan() - t > 0 and PI - (PI / 2 + t - fb.atan()) > 0):
        return "order R"
    for side, i, j, kind, fn in fams:
        if not (fn(kb, fb) < 0):
            return f"{side} {i}-{j} {kind}"
    return "ok"


def cover(name, fams, ms, k0, k1, f0, f1, d=0, maxd=14):
    r = box_ok(name, fams, ms, k0, k1, f0, f1)
    if r == "ok":
        return 1, []
    if d >= maxd:
        return 0, [(float(k0), float(f0), r)]
    n, bad = 0, []
    if (k1 - k0) >= 4 * (f1 - f0):
        parts = [((k0, (k0 + k1) / 2), (f0, f1)), (((k0 + k1) / 2, k1), (f0, f1))]
    else:
        parts = [((k0, k1), (f0, (f0 + f1) / 2)), ((k0, k1), ((f0 + f1) / 2, f1))]
    for (a, b), (c, e) in parts:
        x, y = cover(name, fams, ms, a, b, c, e, d + 1, maxd)
        n += x
        bad += y
        if len(bad) > 5:
            break
    return n, bad


RANGES = {"C": ("0.661", "0.714"), "C2": ("0.661", "0.714"), "Z": ("0.960", "0.970")}

if __name__ == "__main__":
    out = {}
    for name in [x for x in ("C", "C2", "Z") if len(sys.argv) < 2 or x in sys.argv[1:]]:
        fams, ms = classify(name)
        out[name + " touching"] = [
            f"{s} {i}-{j}" for s, i, j, kd, _ in fams if kd == "touch"
        ]
        k0, k1 = (mpf(x) for x in RANGES[name])
        n, bad = 0, []
        for q in range(20):
            x, y = cover(
                name,
                fams,
                ms,
                k0 + (k1 - k0) * q / 20,
                k0 + (k1 - k0) * (q + 1) / 20,
                mpf(0),
                mpf("0.012"),
            )
            n += x
            bad += y
        out[name + " boxes"], out[name + " fails"] = n, bad
        print(name, out[name + " touching"], n, bad[:3], flush=True)
    # controls
    fams, ms = classify("C2", m2scale=sp.Rational(999, 1000))
    out["control C2 M^2 x .999 fails"] = bool(
        cover("C2", fams, ms, mpf("0.661"), mpf("0.714"), mpf(0), mpf("0.012"), maxd=8)[
            1
        ]
    )
    fams, ms = classify("C2", hslope=sp.Rational(1, 2))
    out["control C2 slope .5 fails"] = bool(
        cover("C2", fams, ms, mpf("0.661"), mpf("0.714"), mpf(0), mpf("0.012"), maxd=8)[
            1
        ]
    )
    fams, ms = classify("Z", m2scale=sp.Rational(999, 1000))
    out["control Z M^2 x .999 fails"] = bool(
        cover("Z", fams, ms, mpf("0.960"), mpf("0.970"), mpf(0), mpf("0.012"), maxd=8)[
            1
        ]
    )
    print(out)
    json.dump(out, open("rt4_high_smallf.json", "w"), indent=1, default=str)
