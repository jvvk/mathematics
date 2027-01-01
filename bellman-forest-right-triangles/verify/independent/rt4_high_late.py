"""Claude: RT4 high.md "Both t late" (k >= .663), own code.
Masses p at u = 0, cA at u = pi + t, and their mirrors (c = cos t, t = atan k), with
A = (1 - sqrt(4c^2 - r^2))/2, p = 1/2 - A; down split equally. Report left list (right by symmetry):
  t: (1,r)/2 | pi/2 - t: p(1,k) | pi/2: (A,0) | down: (0, -R/2 + kA).
1. engine: engine2.build of the four unit tests reproduces this list on both sides (k samples, 1e-40), down halves.
2. sympy: full sum (1,0); suffix from slot 1 has norm^2 1/(4 s^2); suffix from slot 2 has norm^2 1 (the quadratic for A).
3. interval, k-boxes on [.663, .9695]: every other permitted interval (without down: inside slots 1..2; with down:
   suffixes) has norm < 1, 1/(4s^2) < 1, A real and 0 < A < 1/2, and 2(p + cA) >= min(P, V(k, .12)) (D in bounds.py).
   So the lower bound for this order is 2(p+cA) >= min(P, W) (V(k, .12) >= W = min_m V).
Controls: comparison with 2(p+cA) scaled by .99 must fail somewhere; a norm test at 1/1.01 must fail."""

import json

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, ctx

import engine2 as E
from boxes import ball
from rt4_high_paths import LEN, ks, ms_

ctx.prec = 160
SQ = [{"sqrt": lambda v: v.sqrt()}]
Pf = sp.lambdify((ks,), LEN["P"], modules=SQ)
Vf = sp.lambdify((ks, ms_), LEN["W"], modules=SQ)


def parts(k):
    r = 1 / k
    R = k + r
    c = 1 / (1 + k * k).sqrt()
    s = k * c
    A = (1 - (4 * c * c - r * r).sqrt()) / 2
    p = arb(1) / 2 - A
    return r, R, c, s, A, p


def report_list(k):
    r, R, c, s, A, p = parts(k)
    return [(arb(1) / 2, r / 2), (p, p * k), (A, arb(0)), (arb(0), -R / 2 + k * A)]


def engine_match(kv):
    k = arb(kv)
    r, R, c, s, A, p = parts(k)
    t = k.atan()
    atoms = [
        (lambda kk: arb(0), lambda kk: p, "h", (), False),
        (lambda kk: arb(0), lambda kk: p, "p", (), True),
        (lambda kk: E.PI + t, lambda kk: c * A, "X", (), False),
        (lambda kk: -(E.PI + t), lambda kk: c * A, "Y", (), True),
    ]
    L, Rr, _ = E.build(k, k, atoms, [], arb(0), {"L": [], "R": []})
    out = []
    for side, els in (("L", L), ("R", Rr)):
        nd = sorted(
            [e for e in els if "down" not in e.tags],
            key=lambda e: float(e.phi_lo.mid()),
        )
        groups = {}
        for e in nd:
            key = round(float(e.phi_lo.mid()), 12)
            gx, gy = groups.get(key, (arb(0), arb(0)))
            groups[key] = (gx + e.vec[0], gy + e.vec[1])
        down = sum((e.vec[1] for e in L + Rr if "down" in e.tags), arb(0)) / 2
        got = [groups[key] for key in sorted(groups)] + [(arb(0), down)]
        exp = report_list(k)
        out.append(
            len(got) == 4
            and all(
                abs(float((g[i] - x[i]).mid())) < 1e-40
                for g, x in zip(got, exp)
                for i in (0, 1)
            )
        )
    return all(out)


def sym_checks():
    k = sp.symbols("k", positive=True)
    r = 1 / k
    R = k + r
    c = 1 / sp.sqrt(1 + k * k)
    s = k * c
    A = (1 - sp.sqrt(4 * c * c - r * r)) / 2
    p = sp.Rational(1, 2) - A
    rows = [(sp.Rational(1, 2), r / 2), (p, p * k), (A, 0), (0, -R / 2 + k * A)]
    S = lambda i: (sum(x for x, _ in rows[i:]), sum(y for _, y in rows[i:]))
    z = lambda e: sp.simplify(sp.expand(e)) == 0
    out = {}
    out["full sum (1,0)"] = z(S(0)[0] - 1) and z(S(0)[1])
    out["suffix 1: norm^2 = 1/(4s^2)"] = z(
        S(1)[0] ** 2 + S(1)[1] ** 2 - 1 / (4 * s * s)
    )
    # suffix 2: (A, kA - R/2); A^2 - A + (R^2/4 - 1)/(1+k^2) ... use the quadratic A^2 - A + (1 - 4c^2 + r^2)/4 = 0
    q = sp.expand(A**2 - A + (1 - (4 * c * c - r * r)) / 4)
    out["A solves its quadratic"] = z(q)
    n2 = S(2)[0] ** 2 + S(2)[1] ** 2 - 1
    out["suffix 2: norm^2 = 1"] = z(n2) or z(sp.radsimp(sp.together(n2)))
    # control: suffix 2 at 1.01 A must not give norm one
    rows_bad = [
        (A * sp.Rational(101, 100), 0),
        (0, -R / 2 + k * A * sp.Rational(101, 100)),
    ]
    nb = sum(x for x, _ in rows_bad) ** 2 + sum(y for _, y in rows_bad) ** 2 - 1
    out["control rejected"] = not z(sp.radsimp(sp.together(nb)))
    return out


def box(k0, k1, scale=arb(1), ntest=arb(1)):
    k = ball(k0, k1)
    r, R, c, s, A, p = parts(k)
    disc = 4 * c * c - r * r
    if not (disc > 0 and A > 0 and A < arb(1) / 2):
        return "A"
    rows = report_list(k)
    one = ntest * ntest
    # without down: intervals inside slots 1..2
    for i, j in ((1, 1), (2, 2), (1, 2)):
        x = sum((rows[q][0] for q in range(i, j + 1)), arb(0))
        y = sum((rows[q][1] for q in range(i, j + 1)), arb(0))
        if not (x * x + y * y < one):
            return f"no down {i}..{j}"
    # with down: suffixes 0 and 2 are exact (norm 1, sympy); suffix 1 is 1/(2s) < 1; down alone
    if not (1 / (4 * s * s) < one):
        return "suffix 1"
    if not (rows[3][1] * rows[3][1] < one):
        return "down alone"
    lb = 2 * (p + c * A) * scale
    tgt_P, tgt_V = Pf(k), Vf(k, arb("0.12"))
    if not (lb >= tgt_P or lb >= tgt_V):
        return "compare"
    return "ok"


def cover(k0, k1, depth=0, maxd=30, **kw):
    res = box(k0, k1, **kw)
    if res == "ok":
        return 1, []
    if depth >= maxd:
        return 0, [(float(k0), res)]
    mid = (k0 + k1) / 2
    a, ba = cover(k0, mid, depth + 1, maxd, **kw)
    if len(ba) > 5:
        return a, ba
    b, bb = cover(mid, k1, depth + 1, maxd, **kw)
    return a + b, ba + bb


if __name__ == "__main__":
    from mpmath import mpf

    out = {"engine": all(engine_match(v) for v in ("0.663", "0.75", "0.9", "0.9695"))}
    out["sympy"] = sym_checks()
    n, bad = cover(mpf("0.663"), mpf("0.9695"))
    out["boxes"], out["fails"] = n, bad
    _, cbad = cover(mpf("0.663"), mpf("0.9695"), maxd=12, scale=arb("0.99"))
    _, nbad = cover(mpf("0.663"), mpf("0.9695"), maxd=12, ntest=arb(1) / arb("1.01"))
    out["control compare x.99 fails"] = bool(cbad)
    out["control norm 1/1.01 fails"] = bool(nbad)
    print(out)
    json.dump(out, open("rt4_high_late.json", "w"), indent=1, default=str)
