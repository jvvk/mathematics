"""Claude: RT4 high.md "At least one t early", cases A, B, C, E of cert.py, own code.
Weights (h, p, w, z, u, v, T) at grid corners come from certificates/RT4/{A,B,C,E}.json, used as DATA only (units 1e-9;
their rows are 2k x mine, so their |row| <= 2k is my |S| <= 1). On a box the measure is the multilinear interpolant of
its eight corner weights (any choice of measure per point is valid). The interpolant may be subdivided further: its
restriction to a sub-box is the multilinear interpolant of its own (exact) corner values.
Test per box (arb): masses >= 0, the case's zero weights, angular order, then every permitted interval S
(rt4_high_local.lists; cert.py's rule: A, B, E without down start >= 1, with down start <= 1; C left the same, C right
without down start >= 3, with down all suffixes) has |S| * target < mass, mass = h + p + W1 sqrt(1+f^2) + U sqrt(1+g^2).
Target: P(k) for data boxes whose middle is below .71145, else V(k, m0) with a fixed m0 per box (V(k, m0) >= W(k));
both are >= min(P, W), so either choice is valid on any box.
Tree: cert.py's split rule (argmax of [dk, 1.6 df, 1.6 dg], integer midpoints) on the same ranges and skips (F0 > G1;
k >= .96 with f <= .012, the small-f strip; A's inner region, rt4_high_local.py). A box whose eight corners are in the
data is tested; on failure it goes to its children if their corners are all in the data, otherwise its interpolant is
subdivided (own split, depth <= SUBD). Checkpointed per (case, k range)."""

import json
from fractions import Fraction
import os
import sys

import engine2 as E
import rt4_high_local as HL
from boxes import ball
from flint import arb, ctx
from mpmath import diff as mdiff
from mpmath import findroot, mp, mpf
from rt4_high_late import Pf, Vf

ctx.prec = 160
mp.dps = 30
DD = 10**9
CUT = 174000000
ROUTE = "../certificates/RT4/"
DB = {c: json.load(open(ROUTE + c + ".json")) for c in "ABCE"}
SUBD = int(os.environ.get("SUBD", "9"))
PSCALE = arb(1)  # control hook: target x PSCALE


def corner(mode, K, F, G):
    r = DB[mode].get(f"{K},{F},{G}")
    return None if r is None else [Fraction(x, DD) for x in r]


def A_(q):
    """exact rational -> arb (one rounding)."""
    return arb(q.numerator) / q.denominator if isinstance(q, Fraction) else q


@__import__('functools').lru_cache(None)
def m0_for(kmid):
    Vm = lambda mm: mdiff(lambda x: float_V(kmid, x), mm)
    return mpf(round(float(findroot(Vm, mpf("0.12"))), 5))


def float_V(k, m):
    L = mp.sqrt(1 + m * m)
    R = k + 1 / k
    a = m + 4 * ((1 + k * m) / L - 1) / R
    return L * mp.sqrt(1 + a * a) / (1 + k * m)


def skip_rule(mode, side):
    def sk(i, j, lst, hd):
        if not hd:
            return i == 0 or (mode == "C" and side == "R" and i <= 2)
        return i > 1 and not (mode == "C" and side == "R")

    return sk


class Du:
    """forward-mode dual over arb, gradient in the box coordinates (lam, mu, nu)."""

    __slots__ = ("v", "g")

    def __init__(s, v, g=(0, 0, 0)):
        s.v = v if isinstance(v, arb) else arb(v)
        s.g = tuple(x if isinstance(x, arb) else arb(x) for x in g)

    @staticmethod
    def lift(x):
        return x if isinstance(x, Du) else Du(x)

    def __add__(s, o):
        o = Du.lift(o)
        return Du(s.v + o.v, tuple(a + b for a, b in zip(s.g, o.g)))

    __radd__ = __add__

    def __neg__(s):
        return Du(-s.v, tuple(-a for a in s.g))

    def __sub__(s, o):
        return s + (-Du.lift(o))

    def __rsub__(s, o):
        return Du.lift(o) - s

    def __mul__(s, o):
        o = Du.lift(o)
        return Du(s.v * o.v, tuple(a * o.v + s.v * b for a, b in zip(s.g, o.g)))

    __rmul__ = __mul__

    def __truediv__(s, o):
        o = Du.lift(o)
        q = s.v / o.v
        return Du(q, tuple((a - q * b) / o.v for a, b in zip(s.g, o.g)))

    def __rtruediv__(s, o):
        return Du.lift(o) / s

    def sqrt(s):
        r = s.v.sqrt()
        return Du(r, tuple(a / (2 * r) for a in s.g))


def sq(x):
    return x * x


def quantities(mode, lam, mu, nu, C8, box01, m0):
    """rows (L, R), mass, target; generic in arb or Du."""
    (K0, K1), (F0, F1), (G0, G1) = box01
    k = arb(K0) / DD + lam * (arb(K1 - K0) / DD)
    f = arb(F0) / DD + mu * (arb(F1 - F0) / DD)
    g = arb(G0) / DD + nu * (arb(G1 - G0) / DD)
    wts = []
    for n in range(7):
        # monomial form: first differences b, c, d plus second/third differences (small), each variable's
        # interval entering once per monomial; tight in every direction
        c = [[[A_(C8[x][y][z][n]) for z in (0, 1)] for y in (0, 1)] for x in (0, 1)]
        a0 = c[0][0][0]
        b = c[1][0][0] - a0
        cc = c[0][1][0] - a0
        d = c[0][0][1] - a0
        e = c[1][1][0] - c[1][0][0] - c[0][1][0] + a0
        f_ = c[1][0][1] - c[1][0][0] - c[0][0][1] + a0
        g_ = c[0][1][1] - c[0][1][0] - c[0][0][1] + a0
        h_ = (c[1][1][1] - c[1][1][0] - c[1][0][1] - c[0][1][1]
              + c[1][0][0] + c[0][1][0] + c[0][0][1] - a0)
        wts.append(a0 + lam * b + mu * cc + nu * d + lam * mu * e + lam * nu * f_ + mu * nu * g_ + lam * mu * nu * h_)
    h, p, w, z, u, v, T = wts
    if mode != "A":
        v = arb(0)
    if mode == "E":
        z = arb(0)
    if mode == "C":
        u = arb(0)
    r = 1 / k
    R = k + r
    W1, U = w + z, u + v

    def side(f, g, w, z, h, p, W1, U, T):
        return [
            (w * R * f, w * R),
            (z * R * f, z * R),
            (h, h * r),
            (p, p * k),
            (U * (1 + k * g), U * (g - k)),
            (W1 * (1 - r * f), W1 * (-r - f)),
            (0 * T, -T),
        ]

    rows = (side(f, g, w, z, h, p, W1, U, T), side(g, f, u, v, p, h, U, W1, R * (h + p) - T))
    mass = h + p + W1 * (1 + f * f).sqrt() + U * (1 + g * g).sqrt()
    if m0 is None:
        R2 = R * R
        a = ((4 * R2 - 9).sqrt() - R) / 3
        tgt = 1 / (1 + a * a).sqrt()
    else:  # V(k, m0) >= W(k)
        m = arb(str(m0))
        L = (1 + m * m).sqrt()
        a = m + 4 * ((1 + k * m) / L - 1) / R
        tgt = L * (1 + a * a).sqrt() / (1 + k * m)
    return rows, mass, tgt * PSCALE, (h, p, w, z, u, v), (k, f, g)


def test(mode, kb, fb, gb, C8, box01, m0):
    """C8[x][y][z] corner weight lists on the box with integer corners box01; kb, fb, gb unused (kept for callers).
    Plain enclosure for signs and order; mean-value form for N = mass^2 - target^2 |S|^2 > 0 per interval."""
    (K0, K1), (F0, F1), (G0, G1) = box01
    unit = arb("0.5", "0.5")  # exactly [0, 1]
    half = arb("0.5")
    lam = unit
    mu = unit if F1 > F0 else arb(0)
    nu = unit if G1 > G0 else arb(0)
    # multilinear interpolant: its minimum over the box is at a vertex; exact rationals
    if any(C8[x][y][z][q] < 0 for x in (0, 1) for y in (0, 1) for z in (0, 1) for q in range(6)):
        return "neg"
    rows, mass, tgt, ms, (k, f, g) = quantities(mode, lam, mu, nu, C8, box01, m0)
    t = k.atan()
    for x, y in ((f, g), (g, f)):
        an = [x.atan(), t, E.PI / 2 - t, E.PI / 2 + t - y.atan(), E.PI - t + x.atan(), E.PI]
        if not all(an[i + 1] - an[i] > 0 for i in range(5)):
            return "order"
    if __import__("rt4_bern").bern_ok(mode, C8, box01, m0):  # polarised corner test (rt4_bern.py docstring)
        return "ok"
    # midpoint values (points) and gradient enclosures on the box
    lm, mm, nm = half, (half if F1 > F0 else arb(0)), (half if G1 > G0 else arb(0))
    rows0, mass0, tgt0, _, _ = quantities(mode, lm, mm, nm, C8, box01, m0)
    dl = Du(lam, (1, 0, 0))
    dm = Du(mu, (0, 1, 0)) if F1 > F0 else Du(arb(0))
    dn = Du(nu, (0, 0, 1)) if G1 > G0 else Du(arb(0))
    rowsD, massD, tgtD, _, _ = quantities(mode, dl, dm, dn, C8, box01, m0)
    rad = arb(0, "0.5")
    for si, sname in ((0, "L"), (1, "R")):
        sk = skip_rule(mode, sname)
        n = 7
        for i in range(n):
            X0 = Y0 = arb(0)
            XD = YD = Du(arb(0))
            for j in range(i, n):
                X0 += rows0[si][j][0]
                Y0 += rows0[si][j][1]
                XD = XD + rowsD[si][j][0]
                YD = YD + rowsD[si][j][1]
                if sk(i, j, None, j == n - 1):
                    continue
                N0 = sq(mass0) - sq(tgt0) * (sq(X0) + sq(Y0))
                ND = massD * massD - tgtD * tgtD * (XD * XD + YD * YD)
                enc = N0 + sum((gi * rad for gi in ND.g), arb(0))
                plain = sq(mass) - sq(tgt) * (sq(sum((rows[si][q][0] for q in range(i, j + 1)), arb(0))) + sq(sum((rows[si][q][1] for q in range(i, j + 1)), arb(0))))
                if not (enc > 0 or plain > 0):
                    return f"{sname} {(i, j)}"
    return "ok"


def interp_corners(C8, box01, sub):
    """exact (rational) corner values of the interpolant on the integer sub-box sub."""
    (K0, K1), (F0, F1), (G0, G1) = box01
    out = [[[None] * 2 for _ in range(2)] for _ in range(2)]
    for X in (0, 1):
        for Y in (0, 1):
            for Z in (0, 1):
                l = Fraction(sub[0][X] - K0, K1 - K0)
                m = Fraction(sub[1][Y] - F0, F1 - F0) if F1 > F0 else Fraction(0)
                n_ = Fraction(sub[2][Z] - G0, G1 - G0) if G1 > G0 else Fraction(0)
                vals = []
                for q in range(7):
                    acc = Fraction(0)
                    for x in (0, 1):
                        for y in (0, 1):
                            for z in (0, 1):
                                c = (l if x else 1 - l) * (m if y else 1 - m) * (n_ if z else 1 - n_)
                                acc += c * C8[x][y][z][q]
                    vals.append(acc)
                out[X][Y][Z] = vals
    return out


def subtest(mode, C8, box01, m0, depth=0):
    (K0, K1), (F0, F1), (G0, G1) = box01
    if F0 > G1 or (F0 == G1 and (F1 > F0 or G1 > G0)):
        # (a degenerate box, f = g = F0 only as in mode E, has no neighbour: it is tested, never skipped)
        # outside the certified half f <= g (the other half follows by the left-right symmetry f <-> g), as in rec;
        # with F0 = G1 the box meets f <= g only on the line f = g = F0, which lies in the neighbouring box of the
        # same tree with G range starting at F0 (F0 <= its G1, so it is tested)
        return 0, []
    kb, fb, gb = (
        ball(mpf(K0) / DD, mpf(K1) / DD),
        ball(mpf(F0) / DD, mpf(F1) / DD),
        ball(mpf(G0) / DD, mpf(G1) / DD),
    )
    r = test(mode, kb, fb, gb, C8, box01, m0)
    if r == "ok":
        return 1, []
    # the other target (P, or V(k, m0) with m0 at this sub-box's middle): both are >= min(P, W) at every k, so
    # either is valid on any box; a leaf straddling the P = W crossing near .71145 needs P below it and V above
    km = mpf(K0 + K1) / 2 / DD
    alt = m0_for(km) if m0 is None else None
    if test(mode, kb, fb, gb, C8, box01, alt) == "ok":
        return 1, []
    if depth >= SUBD:
        return 0, [(K0, F0, G0, r)]
    ws = [K1 - K0, 1.6 * (F1 - F0), 1.6 * (G1 - G0)]
    i = ws.index(max(ws))
    n, bad = 0, []
    sides = [[K0, K1], [F0, F1], [G0, G1]]
    lo, hi = sides[i]
    mid = (lo + hi) // 2
    for part in ((lo, mid), (mid, hi)):
        s2 = [list(x) for x in sides]
        s2[i] = list(part)
        sub = tuple(tuple(x) for x in s2)
        a, b = subtest(mode, interp_corners(C8, box01, sub), sub, m0, depth + 1)
        n += a
        bad += b
        if len(bad) > 5:
            break
    return n, bad


def inner(K, F, G):
    m = (F[0] + G[0]) // 2
    M = (F[1] + G[1] + 1) // 2
    cap = (
        128000000
        if K[1] <= 770000000
        else 124000000
        if K[1] <= 880000000
        else 118000000
        if K[1] <= 950000000
        else 117000000
    )
    return K[0] >= 710000000 and m >= 100000000 and M <= cap and G[1] - F[0] <= 32000000


LEAF_FILE = "rt4_high_early_leaves.json"
LEAVES = json.load(open(LEAF_FILE)) if os.path.exists(LEAF_FILE) else {}
_last = [0.0]


def _save_leaves(force=False):
    """checkpoint finished data leaves (resumable); progress line at most every 60 s."""
    import time

    if force or time.time() - _last[0] > 60:
        json.dump(LEAVES, open(LEAF_FILE + ".tmp", "w"))
        os.replace(LEAF_FILE + ".tmp", LEAF_FILE)
        nb = sum(v[0] for v in LEAVES.values())
        nf = sum(len(v[1]) for v in LEAVES.values())
        print(f"  progress: {len(LEAVES)} leaves, {nb} boxes, {nf} fails", flush=True)
        _last[0] = time.time()


def m0_box(K):
    """None: target P (box middle below .71145, as cert.py); else V(k, m0), m0 the minimiser of V at the box middle
    (5 places). Either target is >= min(P, W) at every k, so either is valid on any box."""
    if K[0] + K[1] < 2 * 711450000:
        return None
    return m0_for(mpf(K[0] + K[1]) / 2 / DD)


def rec(mode, K, F, G, m0=None):
    m0 = m0_box(K)
    if F[0] > G[1]:
        return 0, [], 0
    if K[0] >= 960000000 and F[1] <= 12000000:
        return 0, [], 1
    if mode == "A" and inner(K, F, G):
        return 0, [], 1
    C8 = [
        [[corner(mode, K[x], F[y], G[z]) for z in (0, 1)] for y in (0, 1)]
        for x in (0, 1)
    ]
    if any(C8[x][y][z] is None for x in (0, 1) for y in (0, 1) for z in (0, 1)):
        return 0, [(K, F, G, "no data")], 0
    box01 = (tuple(K), tuple(F), tuple(G))
    kb, fb, gb = (
        ball(mpf(K[0]) / DD, mpf(K[1]) / DD),
        ball(mpf(F[0]) / DD, mpf(F[1]) / DD),
        ball(mpf(G[0]) / DD, mpf(G[1]) / DD),
    )
    if test(mode, kb, fb, gb, C8, box01, m0) == "ok":
        return 1, [], 0
    a, b, c = K[1] - K[0], F[1] - F[0], G[1] - G[0]
    ws = [a, b * 1.6, c * 1.6]
    i = ws.index(max(ws))
    sets = [list(K), list(F), list(G)]
    lo, hi = sets[i]
    mid = (lo + hi) // 2
    kids = []
    for part in ((lo, mid), (mid, hi)):
        s2 = [list(x) for x in sets]
        s2[i] = list(part)
        kids.append(s2)
    has = all(
        corner(mode, s[0][x], s[1][y], s[2][z]) is not None
        for s in kids
        if not (s[1][0] > s[2][1])
        for x in (0, 1)
        for y in (0, 1)
        for z in (0, 1)
    )
    if has:
        n, bad, sk = 0, [], 0
        for s in kids:
            km = mpf(s[0][0] + s[0][1]) / 2 / DD
            x, y, z = rec(
                mode, s[0], s[1], s[2], m0_for(km) if km >= mpf("0.71145") else m0
            )
            n += x
            bad += y
            sk += z
            if len(bad) > 5:
                break
        return n, bad, sk
    key = f"{mode}|{K[0]},{K[1]}|{F[0]},{F[1]}|{G[0]},{G[1]}"
    if key in LEAVES:
        n, bad = LEAVES[key]
        return n, [tuple(b) for b in bad], 0
    n, bad = subtest(mode, C8, box01, m0)
    LEAVES[key] = [n, bad]
    _save_leaves()
    return n, bad, 0


def ranges(mode):
    return (
        [(661, 714, 12000), (714, 960, 0), (960, 970, 12000)]
        if mode == "C"
        else [(661, 710, 0), (710, 770, 0), (770, 880, 0), (880, 970, 0)]
    )


def run(modes):
    prog = "rt4_high_early.json"
    st = json.load(open(prog)) if os.path.exists(prog) else {}
    for mode in modes:
        for lo, hi, f0 in ranges(mode):
            key = f"{mode} {lo}-{hi}"
            if key in st and not (st[key][1] and os.environ.get("REDO")):
                print(key, st[key][0], st[key][1][:2], flush=True)
                continue
            F = (CUT, CUT) if mode == "E" else (f0 * 1000, CUT)
            G = (0, CUT) if mode == "A" else (CUT, CUT)
            km = mpf(lo + hi) / 2000
            n, bad, sk = rec(mode, (lo * 10**6, hi * 10**6), F, G, m0_for(km))
            _save_leaves(force=True)
            st[key] = [n, bad, sk]
            json.dump(st, open(prog, "w"), indent=1, default=str)
            print(key, n, bad[:3], "skipped", sk, flush=True)


if __name__ == "__main__":
    run(sys.argv[1] if len(sys.argv) > 1 else "EBCA")


def data_leaves(mode, K, F, G):
    """the data leaves the tree hands to subtest, with their m0."""
    got = []
    orig = globals()["subtest"]
    globals()["subtest"] = lambda md, C8, b, m0, depth=0: (got.append((b, m0, C8)) or (1, []))
    try:
        rec(mode, K, F, G)
    finally:
        globals()["subtest"] = orig
    return got


def point_ratios(mode, leaf, K, F, G):
    b, m0, C8 = leaf
    c = interp_corners(C8, b, ((K, K + 1), (F, F + 1), (G, G + 1)))
    rows, mass, tgt, ms, _ = quantities(mode, arb(0), arb(0), arb(0), c, ((K, K + 1), (F, F + 1), (G, G + 1)), m0)
    out = []
    for si in (0, 1):
        sk = skip_rule(mode, "LR"[si])
        for i in range(7):
            for j in range(i, 7):
                if sk(i, j, None, j == 6):
                    continue
                Sx = sum((rows[si][q][0] for q in range(i, j + 1)), arb(0))
                Sy = sum((rows[si][q][1] for q in range(i, j + 1)), arb(0))
                out.append((float(((Sx * Sx + Sy * Sy).sqrt() * tgt / mass).mid()), "LR"[si], i, j))
    out.sort(reverse=True)
    return out[:3], float(mass.mid()), float(tgt.mid())
