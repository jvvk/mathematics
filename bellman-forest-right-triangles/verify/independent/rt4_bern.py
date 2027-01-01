"""Claude: polarised corner test for rt4_high_early boxes (own code; the idea matches cert.py's bp, derived here).

Multiply every row and the mass bound by k > 0. With r = 1/k, R = k + 1/k the scaled rows are polynomials in k of
degree <= 2, in f and g of degree <= 1 beyond the weights, and the weights are the multilinear interpolant of the
eight corner weight vectors. Polarise: weights at slot (x0, y0, z0); k -> (k1 + k2)/2 and k^2 -> k1 k2 with k1, k2
at slots x1, x2; explicit f at slot y1, g at slot z1. Every scaled quantity is then multi-affine in the seven slot
variables, and on the diagonal (all k slots = lambda, f slots = mu, g slots = nu) it equals the true value. A
multi-affine function on the diagonal is the convex combination, with weights prod lambda^x (1 - lambda)^(1-x) ...,
of its 128 corner values; corners with the same key (x0+x1+x2, y0+y1, z0+z1) carry equal weight there, so they may
be summed first. The mass bound uses the tangent line of sqrt(1 + f^2) at the box middle (a minorant, affine in f,
slot y1) and an affine minorant a + b k of 1/target on [K0, K1] (chord of the endpoint enclosures minus
(w/4)(sup phi' - inf phi'), the chord lemma), so k * mass_low * (a + b k) is multi-affine too and is <= k * mass /
target. If |S_key| < B_key for every key and every permitted interval, then |S| = |sum beta S_key| <= sum beta |S_key|
< sum beta B_key <= k * mass / target, i.e. |S| * target < mass on the whole box. Mass >= 0 needs the weights >= 0
(checked at the corners by the caller)."""

from itertools import product

from flint import arb

import rt4_high_early as H


def _phi(k, m0):
    """1 / target, generic (arb or Du)."""
    R = k + 1 / k
    if m0 is None:
        a = ((4 * R * R - 9).sqrt() - R) / 3
        return (1 + a * a).sqrt()
    m = arb(str(m0))
    L = (1 + m * m).sqrt()
    a = m + 4 * ((1 + k * m) / L - 1) / R
    return (1 + k * m) / (L * (1 + a * a).sqrt())


def recip_minorant(K0, K1, m0):
    """(alpha, beta) with alpha + beta k <= 1/target(k) on [K0, K1] (integers, units 1e-9)."""
    k0, k1 = arb(K0) / H.DD, arb(K1) / H.DD
    p0, p1 = _phi(k0, m0), _phi(k1, m0)
    w = k1 - k0
    kk = H.Du(k0 + w * arb("0.5", "0.5"), (1, 0, 0))
    dphi = _phi(kk, m0).g[0]  # phi' enclosure on [K0, K1]
    spread = (dphi.upper() - dphi.lower()) if w > 0 else arb(0)
    beta = (p1 - p0) / w if w > 0 else arb(0)
    alpha = p0 - beta * k0 - w * spread / 4
    return alpha, beta


def kside(f, g, w, z, h, p, W1, U, Tk, k, kk):
    """rows of rt4_high_early.quantities.side times k; Tk is the last row's force times k."""
    return [
        (w * (kk + 1) * f, w * (kk + 1)),
        (z * (kk + 1) * f, z * (kk + 1)),
        (h * k, h),
        (p * k, p * kk),
        (U * (k + kk * g), U * (k * g - kk)),
        (W1 * (k - f), W1 * (-1 - k * f)),
        (arb(0), -Tk),
    ]


def bern_ok(mode, C8, box01, m0):
    (K0, K1), (F0, F1), (G0, G1) = box01
    Ks = (arb(K0) / H.DD, arb(K1) / H.DD)
    Fs = (arb(F0) / H.DD, arb(F1) / H.DD)
    Gs = (arb(G0) / H.DD, arb(G1) / H.DD)
    fm, gm = (Fs[0] + Fs[1]) / 2, (Gs[0] + Gs[1]) / 2
    tf = lambda f: (
        (1 + fm * f) / (1 + fm * fm).sqrt()
    )  # tangent minorant of sqrt(1 + f^2)
    tg = lambda g: (1 + gm * g) / (1 + gm * gm).sqrt()
    al, be = recip_minorant(K0, K1, m0)
    if not all(al + be * kx > 0 for kx in Ks):
        return False
    acc = {}
    for x0, y0, z0 in product((0, 1), repeat=3):
        h, p, w, z, u, v, T = (H.A_(q) for q in C8[x0][y0][z0])
        if mode != "A":
            v = arb(0)
        if mode == "E":
            z = arb(0)
        if mode == "C":
            u = arb(0)
        W1, U = w + z, u + v
        for x1, x2, y1, z1 in product((0, 1), repeat=4):
            k1, k2 = Ks[x1], Ks[x2]
            k, kk = (k1 + k2) / 2, k1 * k2
            f, g = Fs[y1], Gs[z1]
            left = kside(f, g, w, z, h, p, W1, U, T * k, k, kk)
            right = kside(g, f, u, v, p, h, U, W1, (kk + 1) * (h + p) - T * k, k, kk)
            mass_l = h + p + W1 * tf(f) + U * tg(g)
            B = mass_l * (al * k + be * kk)
            key = (x0 + x1 + x2, y0 + y1, z0 + z1)
            a = acc.setdefault(key, [arb(0), [[arb(0), arb(0)] for _ in range(14)]])
            a[0] += B
            for n, (X, Y) in enumerate(left + right):
                a[1][n][0] += X
                a[1][n][1] += Y
    for B, rows in acc.values():
        if not B > 0:
            return False
        for si, sname in ((0, "L"), (1, "R")):
            sk = H.skip_rule(mode, sname)
            for i in range(7):
                X = Y = arb(0)
                for j in range(i, 7):
                    X += rows[si * 7 + j][0]
                    Y += rows[si * 7 + j][1]
                    if sk(i, j, None, j == 6):
                        continue
                    if not (X * X + Y * Y < B * B):
                        return False
    return True
