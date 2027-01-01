"""Certified independent recheck (Claude) of the RH2 lower-bound certificates, 8.05 to 9.75 degrees.

Written from route-r2-RH2/REPORT.md section 5 ("Projection checks for all pairs of rows") and the integer weight
files certs/*.txt only; no code from route-r2-RH2 is used. Arb ball arithmetic (python-flint) at 150 bits.

For every unordered pair of rows XY and band n (50 files XYn.txt) the cube [0, 2^17]^3 is covered by boxes, each
accepted by one of:
  (ARC) contact range test of report section 4 (mass >= 2 F*, proved analytically, see rh2_analytic.py),
  (V)   the two-pair closed form (mass >= 2 sec l), upper band BB, BC, CC,
  (I)   interpolation of the integer corner weights (/1e10, nonnegative, sum 2): corner margin c(A) - |V_I| over all
        prefixes and suffixes exceeds eps = 1/8 sum (2 J D + W D^2) plus the target-curvature allowance.
Coordinates: x0 interpolates A (degrees) across the band, x1 the first row's parameter, x2 the second row's, each
over its tabulated range; an angle is multilinear in (x0, x1, x2), so its range on a box is the hull of its corners.
Atom order: second row reflected (-b, then its atoms descending, negated), then the first row ascending, then b.
(Read from the data: the other order gives negative corner margins off the diagonal; this one gives none.)
Dependencies on the analytic root (checked in rh2_analytic.py): upper band x >= 19.36 and d >= 7.05; lower and
last band x >= 18.95 and d >= 6.4; F* >= sec l on [a2, 9.651]; F* <= sec l and c <= 1/F* below a2.

Usage: cert_rh2.py [run|status|<unit> ...]. Each unit's result is saved to progress_<script stem>.json as it finishes.
"""

from __future__ import annotations

import itertools
import json
import sys
import time
from pathlib import Path

from flint import arb, ctx

ctx.prec = 150
N = 2**17
UNIT = 10**10
HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "certificates" / "RH2" / "certs"
PROGRESS = HERE / f"progress_{Path(__file__).stem}.json"
DEG = arb.pi() / 180
Q = arb  # shorthand

BANDS = {  # band: (A_lo, A_hi, group)
    "1": ("9.6282", "9.75", "upper"),
    "0": ("9.1", "9.6282", "upper"),
    "2": ("8.1", "9.1", "lower"),
    "3": ("8.05", "8.1", "last"),
}


def target(band: str, A: arb) -> arb:
    if band == "1":
        return ((30 - A / 2) * DEG).cos()
    Z = A - 9
    P = Q("0.90316755") + Q("0.0028056") * Z + Q("0.00000415") * Z * Z
    if band == "0":
        return P
    if band == "2":
        y = Q("8.7") - A
        return (
            P + Q("0.000010") * y**3 if y > 0 else (P if y < 0 else P)
        )  # y is exact at corners
    return Q("0.90057942") + Q("0.0027810") * (A - Q("8.075"))


def allowance_coeff(band: str) -> arb:
    return {"1": Q(0), "0": Q("0.00000415"), "2": Q("0.000023"), "3": Q("0.000023")}[
        band
    ]


def row(
    group: str, name: str, a: arb, y: arb
) -> tuple[list[arb], arb | None, arb | None]:
    """Ascending inside atoms (degrees), contact t (arc test) and V start p, for row parameter fraction y."""
    if group == "upper":
        q0 = Q("35.35")
        Q0 = q0 - a
        if name == "A":
            t = Q0 + (Q("19.65") + a - Q0) * y
            return [Q("19.65"), Q("20.45"), t, t + a], t, None
        if name == "B":
            t = Q0 + (q0 - Q0) * y
            return [t - a, t, q0, t + a], None, t - a
        if name == "C":
            t = Q(21) + (Q0 - 21) * y
            return [t, t + a], None, t
        if name == "D":
            t = Q("19.36") + (Q(21) - Q("19.36")) * y
            return [t, Q(21), Q0, t + a], None, None
    else:
        K = Q(26) if group == "lower" else Q("25.85")
        split = Q("20.5") if group == "lower" else Q("20.58")
        if name == "A":
            t = K + (Q("18.95") + a - K) * y
            return [Q("19.5"), Q("20.6"), t, t + a], t, None
        if name == "B":
            t = K + a * y
            return [t - a, t, K + a, t + a], None, None
        if name == "C":
            z = split + (K - split) * y
            return [z, z + a, z + 2 * a], z + a, None
        if name == "F":
            return [K, K + a], None, None
        if name == "E":
            z = Q("18.95") + (split - Q("18.95")) * y
            return [z, z + Q("0.8"), z + Q("1.6"), z + a, z + 2 * a], z + a, None
    raise ValueError((group, name))


def cap_ok(rowname: str, m: arb, cap: arb) -> bool:
    """Contact t <= cap + a, i.e. t - a <= cap. Row E has t - a = z <= split <= cap and row A has
    t - a <= 18.95 < cap by their definitions, so only row C needs the numerical test (an exact tie at
    z = split would otherwise fail on ball rounding)."""
    if rowname in ("A", "E"):
        return True
    return bool(m.upper() <= cap)


def hull(vals: list[arb]) -> arb:
    return arb(min(v.lower() for v in vals)).union(arb(max(v.upper() for v in vals)))


class Unit:
    def __init__(self, name: str) -> None:
        self.name = name
        self.r1, self.r2, self.band = name[0], name[1], name[2]
        lo, hi, self.group = BANDS[self.band]
        self.Alo, self.Ahi = Q(lo), Q(hi)
        self.w: dict[tuple[int, int, int], list[int]] = {}
        for line in (SRC / f"{name}.txt").read_text().split("\n"):
            if line.strip():
                i, j, k, *vals = map(int, line.split())
                assert min(vals) >= 0 and sum(vals) == 2 * UNIT, (
                    f"{name}: weights nonnegative, sum 2"
                )
                self.w[(i, j, k)] = vals
        self.natoms = len(next(iter(self.w.values())))
        self.geo_cache: dict[tuple[int, int, int], tuple] = {}
        self.margin_cache: dict[tuple[int, int, int], arb] = {}
        self.counts = {"arc": 0, "V": 0, "interp": 0}

    def geo(self, pt: tuple[int, int, int]) -> tuple:
        """(A, angles in radians, contacts (c1, c2), V starts (p1, p2))."""
        if pt not in self.geo_cache:
            i, j, k = pt
            A = self.Alo + (self.Ahi - self.Alo) * i / N
            at1, c1, p1 = row(self.group, self.r1, A, Q(j) / N)
            at2, c2, p2 = row(self.group, self.r2, A, Q(k) / N)
            b = 90 - A / 2
            angs = [-b] + [-x for x in reversed(at2)] + at1 + [b]
            assert len(angs) == self.natoms, (self.name, len(angs), self.natoms)
            self.geo_cache[pt] = (A, [x * DEG for x in angs], (c1, c2), (p1, p2))
        return self.geo_cache[pt]

    def corner_margin(self, pt) -> arb:
        if pt not in self.margin_cache:
            A, angs, _, _ = self.geo(pt)
            c = target(self.band, A)
            wt = [arb(x) / UNIT for x in self.w[pt]]
            xs = [a.cos() * f for a, f in zip(angs, wt)]
            ys = [a.sin() * f for a, f in zip(angs, wt)]
            n = len(angs)
            m = None
            for l in range(1, n + 1):
                for sl in (slice(0, l), slice(n - l, n)):
                    d = (
                        c - (sum(xs[sl], arb(0)) ** 2 + sum(ys[sl], arb(0)) ** 2).sqrt()
                    ).lower()
                    m = d if m is None or d < m else m
            self.margin_cache[pt] = m
        return self.margin_cache[pt]

    # ---- ARC ----
    def arc_test(self, corners) -> bool:
        pair = "".join(sorted(self.r1 + self.r2))
        g = [self.geo(p) for p in corners]
        A = hull([x[0] for x in g])
        cs = [
            hull([x[2][s] for x in g]) if g[0][2][s] is not None else None
            for s in (0, 1)
        ]
        if cs[0] is None or cs[1] is None:
            return False
        # contact minus a, multilinear, so its range is the corner hull
        cma = [hull([x[2][s] - x[0] for x in g]) for s in (0, 1)]
        if self.group == "upper":
            return bool(
                pair == "AA"
                and A.upper() <= 9.651
                and all(c.lower() >= Q("27.12") and c.upper() <= Q("28.55") for c in cs)
            )
        if self.group == "lower":
            if pair not in ("AA", "AE", "EE", "CE"):
                return False
            cap = Q("20.6") if A.upper() <= 8.6 else Q("20.5")
            if pair == "CE" and not A.upper() < 8.6:
                return False
            if not all(
                c.lower() >= Q("27.1") and cap_ok(r, m, cap)
                for r, c, m in zip((self.r1, self.r2), cs, cma)
            ):
                return False
            K = Q(26)
        else:
            if pair not in ("AA", "AE", "EE"):
                return False
            if not all(
                c.lower() > Q("27.1") and cap_ok(r, m, Q("20.58"))
                for r, c, m in zip((self.r1, self.r2), cs, cma)
            ):
                return False
            K = Q("25.85")
        # required good interval [max(x, t - a), t - d] inside the row's good [max(18.95, t - a), K]:
        # x >= 18.95 and d >= 6.4 (analytic), so t - d <= t - 6.4 <= K is needed
        return bool(all((c.upper() - Q("6.4")) <= K for c in cs))

    # ---- V ----
    def v_test(self, corners) -> bool:
        if self.group != "upper" or "".join(sorted(self.r1 + self.r2)) not in (
            "BB",
            "BC",
            "CC",
        ):
            return False
        g = [self.geo(pt) for pt in corners]
        A = hull([x[0] for x in g])
        a = A * DEG
        w = hull([x[3][0] for x in g]) * DEG  # first row (reflected side) start
        p = hull([x[3][1] for x in g]) * DEG
        if not (
            p.lower() > 0
            and w.lower() > 0
            and p.upper() < 30 * DEG
            and w.upper() < 30 * DEG
        ):
            return False
        b = (90 - A / 2) * DEG
        l = (30 - A / 2) * DEG
        u, j = p + a, w + a
        thirty = 30 * DEG

        def one(Ac, Cc, Bc, Ec, p, u) -> arb | None:
            if not (Ac > Cc > 0 and Ec > Bc > 0):
                return None
            f = Ec / Bc
            den = Ac * f - Cc
            if not den > 0:
                return None
            r = l.sin() * (f - 1) / den
            if not (
                r > 0
                and r < Q("0.25")
                and r < 2 * (thirty - p).sin()
                and r < 2 * (u - thirty).sin()
            ):
                return None
            return r

        Ap = (b - p).sin() + (b - u).sin()
        Bp = (b + w).sin()
        Cp = (b + p).sin()
        Ep = (b - w).sin() + (b - j).sin()
        r = one(Ap, Cp, Bp, Ep, p, u)
        s = one(Ep, Bp, Cp, Ap, w, j)
        if r is None or s is None:
            return False
        s60 = (60 * DEG).sin()
        return bool(
            s60 - r * (p.sin() + u.sin()) > 0 and s60 - s * (w.sin() + j.sin()) > 0
        )

    # ---- INTERP ----
    def interp_test(self, corners, box):
        if not all(p in self.w for p in corners):
            return False, None
        mstar = min(self.corner_margin(p) for p in corners)
        angs = {p: self.geo(p)[1] for p in corners}
        eps = arb(0)
        per_axis = []
        for axis in range(3):
            lo, hi = box[axis]
            ea = arb(0)
            for i in range(self.natoms):
                D = arb(0)
                J = 0
                for p in corners:
                    if p[axis] != lo:
                        continue
                    q = list(p)
                    q[axis] = hi
                    q = tuple(q)
                    D = arb(max(D.upper(), abs(angs[q][i] - angs[p][i]).upper()))
                    J = max(J, abs(self.w[q][i] - self.w[p][i]))
                W = max(self.w[p][i] for p in corners)
                ea += D * (2 * arb(J) / UNIT + arb(W) / UNIT * D) / 8
            per_axis.append(float(ea.upper()))
            eps += ea
        span = (self.Ahi - self.Alo) * (box[0][1] - box[0][0]) / N
        eps += allowance_coeff(self.band) * span * span / 4
        return bool(arb(mstar) > eps), per_axis

    def certify(self, box) -> bool:
        corners = list(itertools.product(*[(lo, hi) for lo, hi in box]))
        if self.arc_test(corners):
            self.counts["arc"] += 1
            return True
        if self.v_test(corners):
            self.counts["V"] += 1
            return True
        ok, per_axis = self.interp_test(corners, box)
        if ok:
            self.counts["interp"] += 1
            return True
        if per_axis is None:
            per_axis = [float(box[k][1] - box[k][0]) for k in range(3)]
        order = sorted(range(3), key=lambda k: -per_axis[k])

        # prefer an axis whose mid-plane corners are all recorded (the certificate's own subdivision)
        def recorded(axis: int) -> bool:
            lo, hi = box[axis]
            if hi - lo < 2:
                return False
            mid = (lo + hi) // 2
            pts = [list(p) for p in corners if p[axis] == lo]
            for p in pts:
                p[axis] = mid
            return all(tuple(p) in self.w for p in pts)

        cand = [k for k in order if recorded(k)] + [k for k in order if not recorded(k)]
        for axis in cand:
            lo, hi = box[axis]
            if hi - lo >= 2:
                mid = (lo + hi) // 2
                kids = [
                    box[:axis] + [(lo, mid)] + box[axis + 1 :],
                    box[:axis] + [(mid, hi)] + box[axis + 1 :],
                ]
                return all(self.certify(k) for k in kids)
        print(f"  {self.name}: cannot certify or split box {box}", flush=True)
        return False


def load() -> dict:
    return json.loads(PROGRESS.read_text()) if PROGRESS.exists() else {}


def run(names: list[str]) -> int:
    sys.setrecursionlimit(20000)
    prog = load()
    for name in names:
        if name in prog:
            continue
        t0 = time.time()
        u = Unit(name)
        ok = u.certify([(0, N), (0, N), (0, N)])
        prog[name] = {
            "ok": ok,
            **u.counts,
            "corners_file": len(u.w),
            "corners_used": len(u.margin_cache),
            "sec": round(time.time() - t0, 1),
        }
        PROGRESS.write_text(json.dumps(prog, indent=1, sort_keys=True))
        print(name, prog[name], flush=True)
    return status()


def status() -> int:
    prog = load()
    names = sorted(p.stem for p in SRC.glob("*.txt"))
    done = [n for n in names if n in prog]
    tot = {k: sum(prog[n][k] for n in done) for k in ("arc", "V", "interp")}
    bad = [n for n in done if not prog[n]["ok"]]
    print(
        f"units {len(done)}/{len(names)}; boxes {tot} (report: arc 819, V 657, interp 39917); failed {bad}"
    )
    if len(done) == len(names):
        print("RESULT:", "ALL CERTIFIED" if not bad else f"{len(bad)} FAILED")
    return 1 if bad else 0


if __name__ == "__main__":
    args = sys.argv[1:]
    if args == ["status"]:
        sys.exit(status())
    names = sorted(p.stem for p in SRC.glob("*.txt")) if args in ([], ["run"]) else args
    sys.exit(run(names))
