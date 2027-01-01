"""Certified independent recheck (Claude) of the RH5 certificates, 4.823 to 5.9 degrees.

Written from route-r5-RH5/REPORT.md sections 2-6 and the integer weight files weights/*.txt only; no code from
route-r5-RH5 is used. Arb ball arithmetic (python-flint) at 150 bits.

Per side, test (1): with the fixed vector K (section 4) and target f (section 2),
  |S - K| <= e,  |Kbar + P| <= 1 + e for every prefix P (increasing angle),  m >= f + 2.26 e.
Each file <band>_<mode>.txt is one side: the cube [0, 2^16]^3 maps to (A affine over the band, p = L0 - a v,
q = H0 + a w); atoms p, p+a, q, q+a, the mode's extras, then b; weights / 1e13. A box is accepted by
  (LOCAL) |p - r0|, |q - t0| < (h - .003) deg at all corners (section 4 argument: dependency, checked separately), or
  (I)     min corner margin (m - f)/2.26 - E_c - 1e-20 > B0 + .75 (delta a)^2 / 8 + 1e-20, with
          E_c = max(|S - K|, max over sorted prefixes of |Kbar + P| - 1), and at corners k + S_x < .7, S_y - l < .01,
          m < 2 (section 6).
f, K at each corner A come from a certified root of F_r = 0 (sign change of F_r, computed by power series, on a
ball of radius 1e-35 about a Newton point), inside the report's window |r/D - predictor| < .012.
Dependencies: section 4 local Hessian (LOCAL boxes), |k''| + |l''| + |f''|/2.26 < .75 (section 7), section 5 modes.

Usage: cert_rh5.py [run|status|<unit> ...]; results saved per unit to progress_<stem>.json.
"""

from __future__ import annotations

import itertools
import json
import sys
import time
from pathlib import Path

from flint import arb, arb_series, ctx

ctx.prec = 150
N = 2**16
UNIT = 10**13
HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "certificates" / "RH5" / "weights"
PROGRESS = HERE / f"progress_{Path(__file__).stem}.json"
PI = arb.pi()
DEG = PI / 180
Q = arb

BANDS = {
    "4823": ("4.823", "4.824", "0.04"),
    "4824": ("4.824", "4.84", "0.04"),
    "484": ("4.84", "4.87", "0.06"),
    "487": ("4.87", "4.93", "0.10"),
    "493": ("4.93", "5.05", "0.15"),
    "505": ("5.05", "5.30", "0.20"),
    "s530": ("5.30", "5.90", "0.22"),
}


def F(a, r):
    """Section 2: F(a, r) = |J - Q| + |T - J| (works for arb or arb_series r)."""
    b = PI / 2 - a / 2
    cb, sb = b.cos(), b.sin()
    X = 1 / (2 * r.cos())
    c = (X - cb) / sb
    t = b - 2 * c.atan() - a
    z = r + a
    th = (t - z) / 2
    tn = th.sin() / th.cos()
    Jx, Jy = z.cos() - tn * z.sin(), z.sin() + tn * z.cos()
    Tx, Ty = cb + c * sb, sb - c * cb
    d1 = ((Jx - 2 * X) ** 2 + Jy**2).sqrt()
    d2 = ((Tx - Jx) ** 2 + (Ty - Jy) ** 2).sqrt()
    return d1 + d2, dict(X=X, c=c, t=t, J=(Jx, Jy), T=(Tx, Ty), b=b)


def derivs(a: arb, r: arb) -> tuple[arb, arb]:
    s = arb_series([r, 1], prec=3)
    v, _ = F(a, s)
    return v[1], 2 * v[2]


_root_cache: dict[str, tuple] = {}


def target(A: arb) -> tuple[arb, arb, arb]:
    """Certified f, k, l at the exact angle A (degrees, an exact dyadic-rational arb)."""
    key = A.str(50)
    if key in _root_cache:
        return _root_cache[key]
    a = A * DEG
    pred = Q("18.305") + Q("0.205") * (Q("5.9") - A)
    r = arb(pred.mid()) * DEG
    for _ in range(60):
        g, gr = derivs(a, r)
        r = arb((r - g / gr).mid())
    d = Q("1e-35")
    gl, _ = derivs(a, r - d)
    gh, _ = derivs(a, r + d)
    _, grr = derivs(a, r.union(r))
    assert gl < 0 < gh, "no certified sign change of F_r"
    rb = (r - d).union(r + d)
    assert abs(rb / DEG - pred) < Q("0.012"), "root outside the report's window"
    f, g = F(a, rb)
    Jx, Jy = g["J"]
    Tx, Ty = g["T"]
    X, t = g["X"], g["t"]
    assert Jx - 2 * X < 0 and Jy > 0 and Tx - Jx < 0 and Ty - Jy > 0
    x = (-(Jx - 2 * X) / Jy).atan()
    y = (-(Tx - Jx) / (Ty - Jy)).atan()
    s = ((t - y).cos() - (t - x).cos()) / ((1 + (t - rb - a).cos()) * rb.tan())
    k = x.sin() - s * rb.cos()
    l = x.cos() + s * rb.sin()
    assert s > 0 and k > 0 and l > 0 and k * k + l * l < 1
    _root_cache[key] = (f, k, l)
    return _root_cache[key]


def extras(band: str, mode: int, A: arb, p: arb, q: arb, L0: arb, H0: arb) -> list[arb]:
    a = A
    M = Q("26.96")
    Ms = [Q("26.78"), Q("26.90"), Q("27.02")]
    if band not in ("4823", "4824"):
        return [[p + 2 * a], [q - a], [L0 + a, H0]][mode]
    if mode == 0:
        return [L0, p + 2 * a]
    if mode == 1:
        return [H0 + a, q - a]
    if band == "4824":
        return [[L0 + a, H0, M], [L0 + a, H0, M - a, M + a]][mode - 2]
    if mode == 2:
        return [L0 + a, H0] + Ms
    Mi = Ms[mode - 3]
    return [L0 + a, H0, Mi - a, Mi + a]


class Unit:
    def __init__(self, name: str) -> None:
        self.name = name
        self.band, m = name.split("_")
        self.mode = int(m)
        lo, hi, h = BANDS[self.band]
        self.Alo, self.Ahi, self.h = Q(lo), Q(hi), Q(h)
        self.w: dict[tuple[int, int, int], list[int]] = {}
        for line in (SRC / f"{name}.txt").read_text().split("\n"):
            if line.strip():
                i, j, k, *vals = map(int, line.split())
                assert min(vals) >= 0, f"{name}: negative weight"
                self.w[(i, j, k)] = vals
        self.natoms = len(next(iter(self.w.values())))
        self.geo_cache: dict = {}
        self.margin_cache: dict = {}
        self.counts = {"local": 0, "interp": 0}

    def geo(self, pt):
        if pt not in self.geo_cache:
            i, j, k = pt
            A = self.Alo + (self.Ahi - self.Alo) * i / N  # degrees
            r0 = Q("18.307") + Q("0.205") * (Q("5.9") - A)
            t0 = Q("30.258") + Q("0.648") * (Q("5.9") - A)
            L0, H0 = r0 + Q("0.555") * A, t0 - Q("0.555") * A
            p, q = L0 - A * j / N, H0 + A * k / N
            b = 90 - A / 2
            angs = (
                [p, p + A, q, q + A]
                + extras(self.band, self.mode, A, p, q, L0, H0)
                + [b]
            )
            assert len(angs) == self.natoms, (self.name, len(angs), self.natoms)
            self.geo_cache[pt] = (A, [x * DEG for x in angs], (p - r0, q - t0))
        return self.geo_cache[pt]

    def corner_margin(self, pt) -> arb:
        if pt not in self.margin_cache:
            A, angs, _ = self.geo(pt)
            f, k, l = target(A)
            wt = [arb(x) / UNIT for x in self.w[pt]]
            m = sum(wt, arb(0))
            assert m < 2, f"{self.name}: mass not below two"
            order = sorted(range(len(angs)), key=lambda i: float(angs[i].mid()))
            for u, v in zip(order, order[1:]):
                assert float((angs[v] - angs[u]).upper()) > -1e-24
            Sx = sum((angs[i].cos() * wt[i] for i in order), arb(0))
            Sy = sum((angs[i].sin() * wt[i] for i in order), arb(0))
            assert k + Sx < Q("0.7") and Sy - l < Q("0.01"), (
                f"{self.name}: subset-argument bounds fail"
            )
            Ec = ((Sx - k) ** 2 + (Sy - l) ** 2).sqrt()
            px, py = k, -l
            for i in order:
                px += angs[i].cos() * wt[i]
                py += angs[i].sin() * wt[i]
                Ec = Ec.max((px * px + py * py).sqrt() - 1)
            self.margin_cache[pt] = ((m - f) / Q("2.26") - Ec - Q("1e-20")).lower()
        return self.margin_cache[pt]

    def local_test(self, corners) -> bool:
        lim = self.h - Q("0.003")
        return all(abs(d) < lim for p in corners for d in self.geo(p)[2])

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
            if axis == 0:  # A-span allowance for K and f/2.26 belongs to axis 0 (also for the split choice)
                span = (self.Ahi - self.Alo) * (box[0][1] - box[0][0]) / N * DEG
                ea += Q("0.75") * span * span / 8
            per_axis.append(float(ea.upper()))
            eps += ea
        eps += Q("1e-20")
        return bool(arb(mstar) > eps), per_axis

    def certify(self, box) -> bool:
        corners = list(itertools.product(*[(lo, hi) for lo, hi in box]))
        if self.local_test(corners):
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

        cand = order  # largest error first, lowest index on ties (stable sort); coverage is order-free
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
        f"units {len(done)}/{len(names)}; {tot} (Codex: local 1240, interp 118256, corners 218521); failed {bad}"
    )
    if len(done) == len(names):
        print("RESULT:", "ALL CERTIFIED" if not bad else f"{len(bad)} FAILED")
    return 1 if bad else 0


if __name__ == "__main__":
    args = sys.argv[1:]
    if args == ["status"]:
        sys.exit(status())
    sys.exit(run(all_names() if args in ([], ["run"]) else args))
