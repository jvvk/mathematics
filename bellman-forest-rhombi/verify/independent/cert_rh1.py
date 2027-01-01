"""Certified independent recheck (Claude) of the RH1 six-direction certificate, 9.75 to 30 degrees.

Written from REPORT.md section "Six-direction inequality" and the weights-*.txt data only; no code from
route-r1-RH is used. Arb ball arithmetic (python-flint) at 150 bits.

Claim per band: for every (alpha, v, w) with alpha in the band and v, w in [c - alpha, c], the ordered angles
(-b, -w - alpha, -w, v, v + alpha, b), b = 90 - alpha/2, carry nonnegative masses of total >= 2 sec l
(l = 30 - alpha/2) with every prefix and suffix vector sum of norm <= 1.

Cube coordinates (i, j, k) in [0, 2^14]^3: alpha = s + (e - s) i / 2^14 (degrees), v = c - j alpha / 2^14,
w = c - k alpha / 2^14. A box is accepted only by
  (E) the equal-mass closed form (report (7)) on the interval hull of the box's angles, or
  (I) the interpolation test: corner weights (integers / 1e9, nonnegative, sum 2) have corner margin
      m* = min over corners and prefixes/suffixes of cos l - |V_I| and the interpolation error bound
      eps = 1/8 sum_{i,j} (2 J_ij D_ij + W_i D_ij^2) < m*.
Boxes are produced by bisection from the whole cube, so accepted boxes tile it. The split axis is chosen from the
corner data (which mid-planes carry recorded corners); this affects only which boxes are tried, not soundness.
"""

from __future__ import annotations

import itertools
import sys
from pathlib import Path

from flint import arb, ctx

ctx.prec = 150
N = 2**14
UNIT = 10**9
HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "certificates" / "RH1"
DEG = arb.pi() / 180
BANDS = [
    (9.75, 10.0, 28.0, "weights-9.75.txt"),
    (10.0, 15.0, 28.5, "weights-10.txt"),
    (15.0, 30.0, 30.0, "weights-15.txt"),
]


def exact(x: float) -> arb:
    return arb(str(x))


class Band:
    def __init__(self, s: float, e: float, c: float, fname: str) -> None:
        self.s, self.e, self.c = exact(s), exact(e), exact(c)
        self.w: dict[tuple[int, int, int], list[int]] = {}
        for line in (SRC / fname).read_text().split("\n"):
            if line.strip():
                i, j, k, *vals = map(int, line.split())
                assert len(vals) == 6 and min(vals) >= 0 and sum(vals) == 2 * UNIT, (
                    "weights nonnegative, sum 2"
                )
                self.w[(i, j, k)] = vals
        self.margin_cache: dict[tuple[int, int, int], arb] = {}
        self.n_equal = self.n_interp = 0

    def angles(self, pt: tuple[int, int, int]) -> tuple[list[arb], arb]:
        i, j, k = pt
        al = self.s + (self.e - self.s) * i / N  # degrees
        v = self.c - al * j / N
        w = self.c - al * k / N
        b = 90 - al / 2
        angs = [-b, -w - al, -w, v, v + al, b]
        return [x * DEG for x in angs], ((30 - al / 2) * DEG).cos()

    def corner_margin(self, pt) -> arb:
        if pt not in self.margin_cache:
            angs, c = self.angles(pt)
            wt = [arb(x) / UNIT for x in self.w[pt]]
            xs = [a.cos() * f for a, f in zip(angs, wt)]
            ys = [a.sin() * f for a, f in zip(angs, wt)]
            m = None
            for n in range(1, 7):
                for sl in (slice(0, n), slice(6 - n, 6)):
                    norm = (sum(xs[sl], arb(0)) ** 2 + sum(ys[sl], arb(0)) ** 2).sqrt()
                    d = c - norm
                    lo_d = (
                        d.lower()
                    )  # exact lower endpoint of the ball: a certified lower bound
                    m = lo_d if m is None or lo_d < m else m
            self.margin_cache[pt] = m
        return self.margin_cache[pt]

    def equal_test(self, corners) -> bool:
        angs = [self.angles(p)[0] for p in corners]
        hull = [
            arb(min(row[j].lower() for row in angs)).union(
                arb(max(row[j].upper() for row in angs))
            )
            for j in range(6)
        ]
        b, v, u, w, z = hull[5], hull[3], hull[4], -hull[2], -hull[1]
        l = b - 60 * DEG  # = 30 - alpha/2
        A = (b - v).sin() + (b - u).sin()
        B = (b + w).sin()
        C = (b + v).sin()
        E = (b - w).sin() + (b - z).sin()
        thirty = 30 * DEG

        def one(A, C, B, E, v, u, w_other) -> arb | None:
            if not (A > C > 0 and E > B > 0):
                return None
            f_up = E.upper() / B.lower()
            # r = sin l (f - 1) / (A f - C), increasing in f, decreasing in A, increasing in C
            r_up = l.sin().upper() * (f_up - 1) / (A.lower() * f_up - C.upper())
            if not (
                r_up < 2 * (thirty - v).sin()
                and r_up < 2 * (u - thirty).sin()
                and r_up < arb("0.25")
            ):
                return None
            return r_up

        r_up = one(A, C, B, E, v, u, w)
        s_up = one(E, B, C, A, w, z, v)
        if r_up is None or s_up is None:
            return False
        # outer weights positive: k sin b = sin 60 - r (sin v + sin u) + s sin w >= sin60 - r_up (sin v + sin u)
        k_low = (60 * DEG).sin() - r_up * (v.sin() + u.sin())
        j_low = (60 * DEG).sin() - s_up * (w.sin() + z.sin())
        return bool(k_low > 0 and j_low > 0 and v.lower() >= 0 and w.lower() >= 0)

    def interp_test(self, corners, box) -> bool:
        if not all(p in self.w for p in corners):
            return False, None
        mstar = None
        for p in corners:
            m = self.corner_margin(p)
            mstar = m if mstar is None else arb(min(mstar.lower(), m.lower()))
        if not mstar > 0:
            mstar = arb(0)
        angs = {p: self.angles(p)[0] for p in corners}
        eps = arb(0)
        per_axis = []
        for axis in range(3):
            eps_axis = arb(0)
            lo, hi = box[axis]
            for i in range(6):
                D = arb(0)
                J = 0
                for p in corners:
                    if p[axis] != lo:
                        continue
                    q = list(p)
                    q[axis] = hi
                    q = tuple(q)
                    dth = abs(angs[q][i] - angs[p][i])
                    D = arb(max(D.upper(), dth.upper()))
                    J = max(J, abs(self.w[q][i] - self.w[p][i]))
                W = max(self.w[p][i] for p in corners)
                eps_axis += D * (2 * arb(J) / UNIT + arb(W) / UNIT * D) / 8
            per_axis.append(float(eps_axis.upper()))
            eps += eps_axis
        return bool(mstar > 0 and eps < mstar), per_axis

    def certify(self, box) -> bool:
        """Accept by (E) or (I); otherwise bisect on the axis with the largest interpolation error (angle span if the
        corners are not all recorded). No backtracking: a box that cannot be split or certified fails the band."""
        corners = list(itertools.product(*[(lo, hi) for lo, hi in box]))
        if self.equal_test(corners):
            self.n_equal += 1
            return True
        ok, per_axis = self.interp_test(corners, box)
        if ok:
            self.n_interp += 1
            return True
        if per_axis is None:
            per_axis = []
            angs = {p: self.angles(p)[0] for p in corners}
            for axis in range(3):
                lo, hi = box[axis]
                span = 0.0
                for p in corners:
                    if p[axis] == lo:
                        q = list(p); q[axis] = hi
                        span = max(span, max(float(abs(angs[tuple(q)][i] - angs[p][i]).upper()) for i in range(6)))
                per_axis.append(span)
        for axis in sorted(range(3), key=lambda k: -per_axis[k]):
            lo, hi = box[axis]
            if hi - lo >= 2:
                mid = (lo + hi) // 2
                kids = [box[:axis] + [(lo, mid)] + box[axis + 1:], box[:axis] + [(mid, hi)] + box[axis + 1:]]
                return all(self.certify(k) for k in kids)
        print("  cannot certify or split box", box)
        return False


def main() -> int:
    sys.setrecursionlimit(10000)
    bad = 0
    for s, e, c, fname in BANDS:
        band = Band(s, e, c, fname)
        ok = band.certify([(0, N), (0, N), (0, N)])
        bad += not ok
        print(
            f"band {s}-{e} (c = {c}): {'CERTIFIED' if ok else 'FAILED'}; equal-mass boxes {band.n_equal}, "
            f"interpolation boxes {band.n_interp}; corners in file {len(band.w)}, used {len(band.margin_cache)}"
        )
    print("RESULT:", "ALL CERTIFIED" if bad == 0 else f"{bad} FAILED")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
