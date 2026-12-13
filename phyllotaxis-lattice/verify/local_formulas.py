#!/usr/bin/env python3
"""Check the contact identity (Lemma 3.1), the edge formulas (Lemma 3.2), the constants of Lemma 3.3 and the
update formulas of Lemma 3.4 against direct geometry. Exits nonzero on any failure.

Independent of the certificate programs. Edges are built from Euclidean disks obeying d = b0 - h y; the
geodesic through two centres is the circle centred on the line t = 0 in the (x, t) plane, with tangents
oriented along the direction of travel (no rightward assumption). Rhombus and triangle tops are built as
intersections of hyperbolic circles of radius l and kept only when the resulting front edges are valid
(rightward, with the signs of Lemma 3.4); the number of valid samples is asserted.

    python3 -I local_formulas.py          (needs sympy)
"""

import math
import random

import sympy as sp

TOL = 1e-10
RATES = (0.08, 0.05, 0.02, 0.01)
SAMPLES = 3000


def wrap(a: float) -> float:
    return (a + math.pi) % (2 * math.pi) - math.pi


def symbolic_identity() -> None:
    x1, x2, y1, y2, b0, h = sp.symbols("x1 x2 y1 y2 b0 h", real=True)
    d1, d2, s = b0 - h * y1, b0 - h * y2, sp.sqrt(1 - h**2 / 4)
    t1, t2 = s * d1 / h, s * d2 / h
    contact = (x1 - x2) ** 2 + (y1 - y2) ** 2 - ((d1 + d2) / 2) ** 2
    hyp = (x1 - x2) ** 2 + (s * y1 - s * y2) ** 2 - h**2 / s**2 * t1 * t2
    assert sp.simplify(sp.expand(contact - hyp)) == 0, "contact identity fails"
    assert sp.simplify((t1 - t2) + (s * y1 - s * y2)) == 0, "dt != -dv"


class Geo:
    def __init__(self, h: float) -> None:
        self.h = h
        self.s = math.sqrt(1 - h * h / 4)
        self.k = h / self.s
        self.C = 1 + h * h / (2 * self.s**2)
        self.S = h / self.s**2
        self.l = 2 * math.asinh(h / (2 * self.s))
        self.alpha = math.acos(self.C / (1 + self.C))

    def E(self, a: float) -> float:
        h = self.h
        return a + 2 * math.atan(h * math.cos(a) / (2 + h * math.sin(a)))

    def dist(self, P, Q) -> float:  # points (x, t)
        return math.acosh(
            1 + ((P[0] - Q[0]) ** 2 + (P[1] - Q[1]) ** 2) / (2 * P[1] * Q[1])
        )

    def tangents(self, P, Q):
        """Initial tangent at P and terminal tangent at Q of the geodesic P->Q, as angles in (x, v), v = -t."""
        (px, pt), (qx, qt) = P, Q
        c = ((qx * qx + qt * qt) - (px * px + pt * pt)) / (2 * (qx - px))
        out = []
        for x, t in (P, Q):
            tx, tt = t, -(x - c)  # perpendicular to the radius, in (x, t)
            if tx * (qx - px) + tt * (qt - pt) < 0:  # orient along the travel direction
                tx, tt = -tx, -tt
            out.append(math.atan2(-tt, tx))
        return out[0], out[1]

    def circle_meet(self, A, B):
        """The two intersections of the hyperbolic circles of radius l about A and B (Euclidean circles)."""
        (x1, y1, r1), (x2, y2, r2) = [
            (P[0], P[1] * self.C, P[1] * math.sinh(self.l)) for P in (A, B)
        ]
        dx, dy = x2 - x1, y2 - y1
        dd = math.hypot(dx, dy)
        aa = (r1 * r1 - r2 * r2 + dd * dd) / (2 * dd)
        hh = math.sqrt(r1 * r1 - aa * aa)
        mx, my = x1 + aa * dx / dd, y1 + aa * dy / dd
        return (mx + hh * dy / dd, my - hh * dx / dd), (
            mx - hh * dy / dd,
            my + hh * dx / dd,
        )


def euclid_edge(g: Geo, dP: float, phi: float):
    """Disk at height 0 with diameter dP; touching disk along Euclidean direction phi. Returns (x,t) pair."""
    h, s = g.h, g.s
    r = dP / (1 + h * math.sin(phi) / 2)
    dQ = dP - h * r * math.sin(phi)
    assert abs(r - (dP + dQ) / 2) < 1e-12 and dQ > 0
    return (0.0, s * dP / h), (r * math.cos(phi), s * dQ / h)


def check_rate(h: float, rng: random.Random) -> dict[str, int]:
    g = Geo(h)
    counts = {"edge": 0, "rhombus": 0, "triangle": 0}
    # constants of Lemma 3.3
    assert 0 < math.pi / 3 - g.alpha < h * h
    gam = math.pi - 3 * g.alpha
    assert abs(gam / (math.sqrt(3) * h * h / 4) - 1) < 2 * h * h
    for _ in range(SAMPLES):
        # edges (Lemmas 3.1, 3.2, 3.4 first part)
        P, Q = euclid_edge(g, rng.uniform(0.5, 2), rng.uniform(-1.4, 1.4))
        assert abs(g.dist(P, Q) - g.l) < TOL, "contact is not distance l"
        a, Eq = g.tangents(P, Q)
        th = math.atan2(-(Q[1] - P[1]), Q[0] - P[0])
        w = (Eq - a) / 2
        assert abs(wrap(a + w - th)) < TOL
        assert abs(math.sin(w) - h / 2 * math.cos(th)) < TOL
        assert abs(math.tan(w) - (Q[0] - P[0]) / (P[1] + Q[1])) < TOL
        assert abs(wrap(Eq - g.E(a))) < TOL
        D = g.C + g.S * math.sin(a)
        assert abs(Q[1] / P[1] - 1 / D) < TOL
        assert abs((Q[0] - P[0]) / (g.k * P[1]) - math.cos(a) / (g.s * D)) < TOL
        assert (
            abs(-(Q[1] - P[1]) / (g.k * P[1]) - (math.sin(a) + h / 2) / (g.s * D)) < TOL
        )
        # reflection: the reversed, mirrored edge starts at angle -E(a)
        a_ref, _ = g.tangents((-Q[0], Q[1]), (-P[0], P[1]))
        assert abs(wrap(a_ref + g.E(a))) < TOL
        counts["edge"] += 1

        # rhombus at a notch A->B (down), B->C (up)
        A, B = euclid_edge(g, rng.uniform(0.5, 2), rng.uniform(-1.3, -0.2))
        a, _ = g.tangents(A, B)
        H = rng.uniform(g.alpha + 1e-3, 2 * g.alpha - 1e-3)
        b = math.pi + g.E(a) - H
        D = g.C + g.S * math.sin(b)
        Cc = (B[0] + g.k * B[1] * math.cos(b) / (g.s * D), B[1] / D)
        V1, V2 = g.circle_meet(A, Cc)
        V = (
            V1
            if math.hypot(V1[0] - B[0], V1[1] - B[1])
            > math.hypot(V2[0] - B[0], V2[1] - B[1])
            else V2
        )
        if A[0] < V[0] < Cc[0] and V[1] < A[1] and V[1] < Cc[1] and Cc[0] > B[0] > A[0]:
            ap, _ = g.tangents(A, V)
            bp, _ = g.tangents(V, Cc)
            f = math.atan2(2 * g.C * math.sin(H), g.S**2 - (g.C**2 + 1) * math.cos(H))
            assert abs(math.tan(f / 2) - 1 / (math.tan(H / 2) * g.C)) < TOL
            assert math.pi - H - f > 0
            assert abs(wrap(ap - (a + f))) < TOL, "rhombus a' = a + f fails"
            assert abs(wrap(bp - (g.E(ap) + H - math.pi))) < TOL, "rhombus b' fails"
            assert abs(2 * (math.pi - H - f) / (h * h * math.sin(H)) - 1) < 2 * h * h
            counts["rhombus"] += 1

        # triangle on an up edge A->B
        A, B = euclid_edge(g, rng.uniform(0.5, 2), rng.uniform(0.2, 0.9))
        a, _ = g.tangents(A, B)
        V1, V2 = g.circle_meet(A, B)
        V = V1 if V1[1] < V2[1] else V2  # the upper apex (smaller depth)
        if A[0] < V[0] < B[0]:
            ap, _ = g.tangents(A, V)
            bp, _ = g.tangents(V, B)
            assert abs(wrap(ap - (a + g.alpha))) < TOL, "triangle a' fails"
            assert abs(wrap(bp - (g.E(ap) + g.alpha - math.pi))) < TOL, (
                "triangle b' fails"
            )
            counts["triangle"] += 1
    for kind, n in counts.items():
        assert n >= SAMPLES // 3, f"h={h}: only {n} valid {kind} samples"
    return counts


def main() -> None:
    symbolic_identity()
    rng = random.Random(20261213)
    for h in RATES:
        c = check_rate(h, rng)
        print(
            f"h={h}: residuals below {TOL:g} on {c['edge']} edges, {c['rhombus']} rhombi, "
            f"{c['triangle']} triangles (and reflections)"
        )
    print("OK")


if __name__ == "__main__":
    main()
