"""Claude: independent check of central.md's uniform estimates (6) and the range of n, own code; central.json's
integer witnesses are DATA only (scale S = 1e15).
Model (re-derived from the text): variables v = (p, J, nu_w), w = i/200, |i| <= 25; a = cos M, b = sin M,
M = (pi/2 + t)/2; coordinates (horizontal, downward).
  r = (c(J + aU + bV), p + sJ + c(bU - aV)), R = r + (sp + J)(c, -s), F = (qp + 2cJ + 2bU + 2aV, c^2 p),
  B = p + J + sum sqrt(1 + w^2) nu_w; F = R + sum_w (nu_w + s nu_{-w})(b + aw, -a + bw) (checked: ca + sb = b,
  cb - sa = a).
Lower witnesses (p, J, nu at |i| <= 12; eta in (0, -.002, .002)): (1 + eta)^2 - |r|^2 >= 0, 1 - |R|^2 >= 0, the 25
  backward updates (4) each with 1 - |coef|^2 >= 0, and B - B0 - target >= 0 (target -14, -480, 310 x 1e-6).
Upper witnesses: goal g.v <= H from a nonnegative combination y of rows a.v <= b: direction cuts z x + y <= sqrt(1 + z^2)
  on r (1000 z = 110..180 step 2), R and F (580..900 step 4), the 51 hinge rows (1), and (index -1, not for the B goal)
  -B <= .000014 - B0; valid since sum v <= r_x + r_y <= sqrt 2 < 2 (every coefficient of r_x + r_y is >= 1):
  H - b + 2 min(0, min(a - g)) > 0.
Interpolation: on [k_l, k_r] with u in [0, 1], k and every witness weight linear in u; for each scalar residual f,
  f(u) >= min(f(0), f(1)) - (sup f' - inf f')/4 (f minus its chord is u(1 - u)(mean slope on [0, u] - mean slope on
  [u, 1]) >= -(sup f' - inf f')/4). f' by forward differentiation (Dual) on the u-interval."""

import json

from flint import arb, ctx

ctx.prec = 200
S = 10**15
SRC = "../certificates/RT4/central.json"


class D:
    """forward-mode dual number over arb: value and d/du."""

    __slots__ = ("d", "v")

    def __init__(self, v, d=None):
        self.v = v if isinstance(v, arb) else arb(v)
        self.d = arb(0) if d is None else (d if isinstance(d, arb) else arb(d))

    def __add__(self, o):
        o = o if isinstance(o, D) else D(o)
        return D(self.v + o.v, self.d + o.d)

    __radd__ = __add__

    def __sub__(self, o):
        o = o if isinstance(o, D) else D(o)
        return D(self.v - o.v, self.d - o.d)

    def __rsub__(self, o):
        return D(o) - self

    def __neg__(self):
        return D(-self.v, -self.d)

    def __mul__(self, o):
        o = o if isinstance(o, D) else D(o)
        return D(self.v * o.v, self.v * o.d + self.d * o.v)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = o if isinstance(o, D) else D(o)
        return D(self.v / o.v, (self.d * o.v - self.v * o.d) / (o.v * o.v))

    def sqrt(self):
        r = self.v.sqrt()
        return D(r, self.d / (2 * r))


def model(k):
    """rows, goals as coefficient lists over (p, J, nu_-25..nu_25) with D-valued entries."""
    one = D(1)
    c = one / (one + k * k).sqrt()
    s = k * c
    q = s * c
    a = ((one - s) / 2).sqrt()
    b = ((one + s) / 2).sqrt()
    ws = [arb(i) / 200 for i in range(-25, 26)]
    nv = len(ws) + 2
    rx = [D(0), c] + [c * (a + b * w) for w in ws]
    ry = [one, s] + [c * (b - a * w) for w in ws]
    Rx = [q, 2 * c] + rx[2:]
    Ry = [c * c, D(0)] + ry[2:]
    Fx = [q, 2 * c] + [2 * (b + a * w) for w in ws]
    Fy = [c * c, D(0)] + [D(0)] * len(ws)
    Wc = [one, one] + [D((1 + w * w).sqrt()) for w in ws]
    base = D(arb(107748) / 100000) + D(arb(113) / 1000) * (k - D(arb(36315) / 100000))
    dirs = (
        [(0, l_) for l_ in range(110, 182, 2)]
        + [(1, l_) for l_ in range(580, 901, 4)]
        + [(2, l_) for l_ in range(580, 901, 4)]
    )

    def row(i):
        if i == -1:
            return [-x for x in Wc], D(arb(14) / 10**6) - base
        if i < len(dirs):
            j, l_ = dirs[i]
            X, Y = [(rx, ry), (Rx, Ry), (Fx, Fy)][j]
            z = arb(l_) / 1000
            return [x * z + y for x, y in zip(X, Y)], D((1 + z * z).sqrt())
        jz = i - len(dirs)
        z = ws[jz]
        pos = [D(0), D(0)] + [
            D(max(arb(0), w - z) if bool(w - z >= 0) else arb(0))
            + s * D((-w - z) if bool(-w - z >= 0) else arb(0))
            for w in ws
        ]
        return [
            x * (a - b * z) + y * (b + a * z) + pz for x, y, pz in zip(Rx, Ry, pos)
        ], D((1 + z * z).sqrt())

    neg = lambda X: [-x for x in X]
    e = lambda i: [one if jj == i else D(0) for jj in range(nv)]
    goals = [
        (Wc, base + D(arb(12) / 10**6)),
        (neg(e(0)), D(-arb(85) / 100)),
        (neg(e(1)), D(-arb(8) / 100)),
        ([D(0), D(0)] + [one] * len(ws), D(arb(11) / 100)),
        (rx, D(arb(148) / 1000)),
        (neg(rx), D(-arb(132) / 1000)),
        (Fx, D(arb(65) / 100)),
        (neg(Rx), D(-arb(50) / 100)),
    ]
    return dict(
        c=c,
        s=s,
        q=q,
        a=a,
        b=b,
        ws=ws,
        rx=rx,
        ry=ry,
        Rx=Rx,
        Ry=Ry,
        Fx=Fx,
        Wc=Wc,
        base=base,
        row=row,
        goals=goals,
        ndirs=len(dirs),
    )


def dot(X, Y):
    out = D(0)
    for x, y in zip(X, Y):
        out = out + x * y
    return out


def lower_res(md, wts, eta, target):
    """wts: 27 D weights (p, J, nu at i = -12..12). Residuals that must be >= 0."""
    v = [wts[0], wts[1]] + [D(0)] * 13 + wts[2:] + [D(0)] * 13
    assert len(v) == 53
    s, a, b = md["s"], md["a"], md["b"]
    x, y = dot(md["rx"], v), dot(md["ry"], v)
    one = D(1)
    out = [(one + D(arb(eta) / 1000)) * (one + D(arb(eta) / 1000)) - x * x - y * y]
    x, y = dot(md["Rx"], v), dot(md["Ry"], v)
    out.append(one - x * x - y * y)
    for j in range(12, -13, -1):
        w = arb(j) / 200
        mass = (
            v[25 + j + 2] + s * v[25 - j + 2]
        )  # nu_j + s nu_{-j}  (index 2 + (j + 25))
        x = x + mass * (b + a * w)
        y = y + mass * (
            -a + b * w
        )  # downward convention: the increment is (b + aw, -a + bw)
        out.append(one - x * x - y * y)
    out.append(dot(md["Wc"], v) - md["base"] - D(arb(target) / 10**6))
    return out


def upper_res(md, cert):
    """per goal: H - b + 2 min(0, min(a - g)) as (value D, list of D for a - g); returns list of (H - b, [a - g])."""
    out = []
    for gi, (gvec, H) in enumerate(md["goals"]):
        y = cert[gi]
        if gi == 0:
            assert "-1" not in y
        acoef = [D(0)] * len(gvec)
        bb = D(0)
        for key_, val in y.items():
            assert isinstance(val, int) and val >= 0
            yi = val
            col, cost = md["row"](int(key_))
            acoef = [x + yi * cc for x, cc in zip(acoef, col)]
            bb = bb + yi * cost
        out.append((H, bb, acoef, gvec))
    return out


def lin(a0, a1):
    """weight linear in u on [0, 1]: value at u is a0 + u (a1 - a0); D at an evaluation point u."""
    return a0, a1


def chord_min(f0, f1, fd):
    """lower bound on [0, 1]: min(f(0), f(1)) - (sup f' - inf f')/4."""
    lo = min(f0.lower(), f1.lower())
    spread = fd.upper() - fd.lower()
    return arb(lo) - arb(spread) / 4


def check_interval(kl, kr, A, B):
    """kl, kr integers (k * 1e15); A, B witnesses at the two nodes. True if every residual's chord bound is > 0."""
    kl_, kr_ = arb(kl) / S, arb(kr) / S
    certA, lowA = A
    certB, lowB = B
    keys = [
        sorted({int(h) for h in x} | {int(h) for h in y}) for x, y in zip(certA, certB)
    ]

    def at(u, uder):
        """evaluate all residuals at u (arb), with derivative seed: D(u, 1)."""
        U = D(u, arb(1) if uder else arb(0))
        k = D(kl_) + U * D(kr_ - kl_)
        md = model(k)
        res_low = []
        for wa, wb, eta, tg in zip(lowA, lowB, (0, -2, 2), (-14, -480, 310)):
            wts = [D(arb(x) / S) + U * D(arb(y - x) / S) for x, y in zip(wa, wb)]
            res_low.append(lower_res(md, wts, eta, tg))
        # upper: combination multipliers linear in u
        cert = []
        for gi in range(8):
            cert.append({str(i_): None for i_ in keys[gi]})
        ups = []
        for gi, (gvec, H) in enumerate(md["goals"]):
            acoef = [D(0)] * len(gvec)
            bb = D(0)
            for i_ in keys[gi]:
                ya = certA[gi].get(str(i_), 0)
                yb = certB[gi].get(str(i_), 0)
                assert (
                    isinstance(ya, int) and isinstance(yb, int) and ya >= 0 and yb >= 0
                )
                if gi == 0:
                    assert i_ != -1
                yi = D(arb(ya) / S) + U * D(arb(yb - ya) / S)
                col, cost = md["row"](i_)
                acoef = [x + yi * cc for x, cc in zip(acoef, col)]
                bb = bb + yi * cost
            ups.append((H - bb, [x - gg for x, gg in zip(acoef, gvec)]))
        return res_low, ups

    L0, U0 = at(arb(0), False)
    L1, U1 = at(arb(1), False)
    Ld, Ud = at(arb(0).union(arb(1)), True)
    # lower witnesses
    for w in range(3):
        for i_ in range(len(L0[w])):
            if not (chord_min(L0[w][i_].v, L1[w][i_].v, Ld[w][i_].d) > 0):
                return False, ("lower", w, i_)
    # upper: H - b > -2 min(0, min(a - g)) with each component's chord bound
    for gi in range(8):
        hb = chord_min(U0[gi][0].v, U1[gi][0].v, Ud[gi][0].d)
        mn = min(
            chord_min(U0[gi][1][j_].v, U1[gi][1][j_].v, Ud[gi][1][j_].d)
            for j_ in range(len(U0[gi][1]))
        )
        if not (hb + 2 * min(arb(0), mn) > 0):
            return False, ("upper", gi)
    return True, None


def run():
    db = json.load(open(SRC))
    nodes = {int(k_): v_ for k_, v_ in db.items()}
    acc, fails = [], []

    def rec(l, r, depth=0):
        if l in nodes and r in nodes:
            ok, why = check_interval(l, r, nodes[l], nodes[r])
            if ok:
                acc.append((l, r))
                return True
        m = (l + r) // 2
        if m in nodes and depth < 40:
            return rec(l, m, depth + 1) and rec(m, r, depth + 1)
        fails.append((l, r))
        return False

    for i in range(10):
        x = (363150 + i * 836) * 10**9
        rec(x, x + 836 * 10**9)
        print("block", i, "accepted", len(acc), "fails", len(fails), flush=True)
    lo, hi = min(a for a, b in acc), max(b for a, b in acc)
    covered = sorted(acc)
    contig = all(covered[i][1] == covered[i + 1][0] for i in range(len(covered) - 1))
    print(
        {
            "accepted": len(acc),
            "fails": fails,
            "range": (lo / S, hi / S),
            "contiguous": contig,
        }
    )
    json.dump(
        {"accepted": len(acc), "fails": fails, "range": [lo, hi], "contiguous": contig},
        open("cent_check.json", "w"),
        indent=1,
    )


if __name__ == "__main__":
    run()
