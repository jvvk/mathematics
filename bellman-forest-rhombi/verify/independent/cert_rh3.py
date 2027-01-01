"""Certified independent recheck (Claude) of the RH3 interpolation certificates, 5.9 to 8.05 degrees.

Written from route-r3-RH3/REPORT.md section 8 (row tables, band 11 discretisation, interpolation test) and section 2
(predictors), and the integer weight files weights/*.txt only; no code from route-r3-RH3 or route-r2-RH2 is used.
Arb ball arithmetic (python-flint) at 150 bits.

Files XYn.txt (band n, rows X, Y; in band 11 a digit j names the discretisation row j). For each, the cube
[0, 2^18]^3 is covered by boxes, each accepted by one of:
  (LOCAL) bands 0-3 only, pairs EE (band 0) or TT (bands 1-3), when BOTH contacts are within .48, .41, .22, .10 degrees
          of the section 2 predictor for p on the whole box; these are proved by the section 6 local argument
          (dependency, not checked here);
  (I)     interpolation of the integer corner weights (/1e12, nonnegative, sum 2): the smallest corner margin
          c*(A) - |V_I| over all prefix and suffix sums exceeds eps = 1/8 sum (2 J D + W D^2) plus, in bands 0-3, the
          target allowance .000070 (degree span)^2 / 4.
Coordinates: x0 interpolates A across the band, x1 the first row's parameter, x2 the second row's, each over its listed
range (lower end at 0); fixed rows ignore their coordinate. Angles are multilinear in (x0, x1, x2).
Atom order (read off the data, as in RH2): -b, the second row's atoms descending and negated, the first row's atoms
ascending, b.
Dependencies: section 6 local bounds (bands 0-3, the LOCAL boxes); section 7 (pairs of two local contacts in bands
4-11, which have no weight file); predictor errors (.002 degree for p in bands 0-3); c* <= 1/(half-length)
(verify.py / farther.py claims); the exhaustion argument of section 8 (which rows occur).

Usage: cert_rh3.py [run|status|<unit> ...]. Each unit's result is saved to progress_<script stem>.json as it finishes.
"""

from __future__ import annotations

import itertools
import json
import re
import sys
import time
from pathlib import Path

from flint import arb, ctx

ctx.prec = 150
N = 2**18
UNIT = 10**12
HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "certificates" / "RH3" / "weights"
PROGRESS = HERE / f"progress_{Path(__file__).stem}.json"
DEG = arb.pi() / 180
Q = arb

BANDS = {  # band: (A_lo, A_hi)
    0: ("7.96", "8.05"),
    1: ("7.25", "7.96"),
    2: ("6.85", "7.25"),
    3: ("6.68", "6.85"),
    4: ("6.54", "6.683"),
    5: ("6.4", "6.54"),
    6: ("6.3", "6.4"),
    7: ("6.2", "6.3"),
    8: ("6.1", "6.2"),
    9: ("6", "6.1"),
    10: ("5.96", "6"),
    11: ("5.9", "5.96"),
}
# section 8 constants (degrees): bands 4-5 table and bands 6-11 table
IJKT = {
    4: ("0.065", "0.165", "0.1", "0.19", None),
    5: ("0.1", "0.45", "0.45", "0", None),
    6: ("0.12", "0.8", "0.8", "0", None),
    7: ("0.04", "0.97", "0.9", "0.38", None),
    8: ("0.55", "0.6", "0.55", "0.25", "1"),
    9: ("0.55", "0.6", "0.5", "0", "1.3"),
    10: ("0.55", "0.6", "0.54", "-0.12", "1.3"),
    11: ("0.47", "0.475", "0.54", None, "1.65"),
}
H_CAP = {
    6: "1.30",
    7: "1.51",
    8: "1.58",
    9: "1.62",
    10: "1.62",
    11: "1.62",
}  # section 7 table, H in degrees
LOCAL_R = {0: "0.48", 1: "0.41", 2: "0.22", 3: "0.10"}
C0 = {
    4: "0.89668645",
    5: "0.89668637",
    6: "0.8966862",
    7: "0.8966860",
    8: "0.8966859",
    9: "0.8966855",
    10: "0.8966860",
    11: "0.8966857",
}


def pred_p(A: arb) -> arb:
    Z = A - 8
    return (
        Q("28.7191053")
        - Q("1.02378252") * Z
        + Q("0.03216515") * Z**2
        - Q("0.00176386") * Z**3
    )


def pred_f(A: arb) -> arb:
    return Q("30.13966") - Q("0.14") * (A - Q("6.6"))


def target(band: int, A: arb) -> arb:
    if band <= 3:
        Z = A - 8
        return (
            Q("0.90037260")
            + Q("0.002714533") * Z
            + Q("0.0000542415") * Z**2
            - Q("0.000003569") * Z**3
        )
    u = A - Q("6.6")
    return (
        Q(C0[band])
        + Q("0.002588622") * u
        - Q("0.000218518") * u**2
        + Q("0.000015095") * u**3
    )


def target_second_derivative(band: int, A: arb) -> arb:
    if band <= 3:
        Z = A - 8
        return 2 * Q("0.0000542415") - 6 * Q("0.000003569") * Z
    u = A - Q("6.6")
    return -2 * Q("0.000218518") + 6 * Q("0.000015095") * u


def row(
    band: int, name: str, A: arb, y: arb, tau_override: arb | None = None
) -> tuple[list[arb], arb | None]:
    """Ascending inside atoms (degrees) and contact (for LOCAL routing), parameter fraction y in [0, 1]."""
    if band == 0:
        p0 = Q("25.5")
        if name == "A":
            t = p0 + (Q("18.5") + A - p0) * y
            return [Q(19), Q(21), Q(23), t, t + A], t
        if name == "B":
            t = p0 + A * y
            return [t - A, t, p0 + A, t + A], t
        if name == "C":
            z = Q("21.5") + (p0 - Q("21.5")) * y
            return [z, z + A, z + 2 * A], z + A
        if name == "E":
            z = Q("18.5") + (Q("21.5") - Q("18.5")) * y
            return [z + Q(k) / 2 for k in range(7)] + [z + A, z + 2 * A], z + A
        if name == "F":
            return [p0, p0 + A], None
    elif band <= 3:
        if name == "T":
            t = Q("23.7") + A * y
            return [t - A, t, t + A], t
        if name == "F":
            return [Q("23.7"), Q("23.7") + A], None
    else:
        i, j, k, tau, m = (Q(s) if s is not None else None for s in IJKT[band])
        if tau_override is not None:
            tau = tau_override
        c = pred_f(A)
        L, U = c - A + i, c + j
        if name == "F":
            return ([L, U] if band <= 7 else [c - A - m, U]), None
        if name == "T":
            t = L + (c - k - L) * y
            return [t - A, t, t + A], t
        if name == "N":
            t = (c - k) + (c + Q("0.001") - (c - k)) * y
            return [t - A, t, t + A], t
        if name in ("D", "W"):
            t = (c + Q("0.001")) + (U - (c + Q("0.001"))) * y
            h = c + tau * (t - c)
            if name == "D":
                return [h - 2 * A, t - A, t, t + A], t
            return [h - A, t, t + A], t
        if name == "L":
            l = (c - A - m) + (L - (c - A - m)) * y
            return [l - A, l, U], l
        t = (c - k) + (U - (c - k)) * y  # local contact
        if name == "G":
            return [t - A - Q(H_CAP[band]), t, t + A], t
        if name == "H":
            return [t - A, t, t + A], t
        if name.isdigit() and band == 11:
            jj = int(name)
            s = Q("0.18")
            return [t - 2 * A - s * jj, t - A - s * max(jj - 1, 0), t, t + A], t
    raise ValueError((band, name))


def hull(vals: list[arb]) -> arb:
    return arb(min(v.lower() for v in vals)).union(arb(max(v.upper() for v in vals)))


class Unit:
    def __init__(self, name: str) -> None:
        self.name = name
        mt = re.fullmatch(r"([A-Z0-9])([A-Z0-9])(\d+)", name)
        assert mt, name
        self.r1, self.r2, self.band = mt.group(1), mt.group(2), int(mt.group(3))
        lo, hi = BANDS[self.band]
        self.Alo, self.Ahi = Q(lo), Q(hi)
        # band 10: G pairs use tau = -.45 for the opposite N, D or W (section 8)
        self.tau = Q("-0.45") if self.band == 10 and "G" in (self.r1, self.r2) else None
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
        self.counts = {"local": 0, "interp": 0}
        # concavity (bands 4-11) or the allowance constant (bands 0-3) of the target, on the whole band
        s2 = target_second_derivative(self.band, self.Alo.union(self.Ahi))
        if self.band <= 3:
            assert s2.upper() <= 2 * 0.000070, (
                f"{name}: allowance .000070 does not bound half the second derivative"
            )
        else:
            assert s2 < 0, f"{name}: target not concave"

    def geo(self, pt: tuple[int, int, int]) -> tuple:
        if pt not in self.geo_cache:
            i, j, k = pt
            A = self.Alo + (self.Ahi - self.Alo) * i / N
            at1, c1 = row(self.band, self.r1, A, Q(j) / N, self.tau)
            at2, c2 = row(self.band, self.r2, A, Q(k) / N, self.tau)
            b = 90 - A / 2
            angs = [-b] + [-x for x in reversed(at2)] + at1 + [b]
            assert len(angs) == self.natoms, (self.name, len(angs), self.natoms)
            self.geo_cache[pt] = (A, [x * DEG for x in angs], (c1, c2))
        return self.geo_cache[pt]

    def corner_margin(self, pt) -> arb:
        if pt not in self.margin_cache:
            A, angs, _ = self.geo(pt)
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

    def local_test(self, corners, box) -> bool:
        pair = self.r1 + self.r2
        if not (
            (self.band == 0 and pair == "EE") or (1 <= self.band <= 3 and pair == "TT")
        ):
            return False
        g = [self.geo(p) for p in corners]
        A = hull([x[0] for x in g])
        pr = pred_p(A)
        r = Q(LOCAL_R[self.band])
        for s in (0, 1):
            c = hull([x[2][s] for x in g])
            if not (c.upper() - pr.lower() <= r and pr.upper() - c.lower() <= r):
                return False
        return True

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
        if self.band <= 3:
            span = (self.Ahi - self.Alo) * (box[0][1] - box[0][0]) / N
            eps += Q("0.000070") * span * span / 4
        return bool(arb(mstar) > eps), per_axis

    def certify(self, box) -> bool:
        corners = list(itertools.product(*[(lo, hi) for lo, hi in box]))
        if self.local_test(corners, box):
            self.counts["local"] += 1
            return True
        ok, per_axis = self.interp_test(corners, box)
        if ok:
            self.counts["interp"] += 1
            return True
        if per_axis is None:
            per_axis = [float(box[k][1] - box[k][0]) for k in range(3)]
        order = sorted(range(3), key=lambda k: -per_axis[k])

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


def all_names() -> list[str]:
    return sorted(p.stem for p in SRC.glob("*.txt"))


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
    names = all_names()
    done = [n for n in names if n in prog]
    tot = {
        k: sum(prog[n][k] for n in done) for k in ("local", "interp", "corners_used")
    }
    bad = [n for n in done if not prog[n]["ok"]]
    print(
        f"units {len(done)}/{len(names)}; {tot} (Codex: local 2860, interp 49144, corners 93722); failed {bad}"
    )
    if len(done) == len(names):
        print("RESULT:", "ALL CERTIFIED" if not bad else f"{len(bad)} FAILED")
    return 1 if bad else 0


if __name__ == "__main__":
    args = sys.argv[1:]
    if args == ["status"]:
        sys.exit(status())
    sys.exit(run(all_names() if args in ([], ["run"]) else args))
