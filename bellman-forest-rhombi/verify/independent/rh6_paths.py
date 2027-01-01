"""Independent check of the round-6 witness paths (route-r6-RH6/paths/*.csv).

For a unit-side rhombus of angle a, a curve fits iff two strips of width sin a whose
normals differ by a (mod pi) both contain it. So the curve escapes iff for every
direction t, max(w(t), w(t + a)) >= sin a, where w is the projection width.
This script reads each CSV (real units), rebuilds the curve with its exact arcs,
computes w from the support function, and reports
  ratio = min over t of max(w(t), w(t+a)) / sin a    (escape: >= 1 up to rounding)
  length of the curve vs the E column of the report table.
Shares no code with the route folder.
"""

from __future__ import annotations

import csv
import math
import sys
from pathlib import Path

import numpy as np

ROUTE = Path(__file__).resolve().parents[1] / "certificates" / "RH6"
# E (unit side) from the REPORT table / samples.txt, by file stem
E = {
    "4.822": 0.1885604929332539773,
    "4.7": 0.1838732716843211662,
    "4.2": 0.1646133283903943163,
    "3.5": 0.1375192855511067714,
    "1": 0.03963220959551139525,
    "0.1": 0.003975064247421401049,
}


def load(
    path: Path,
) -> tuple[np.ndarray, list[tuple[float, float, float, float, float]], float]:
    """Return vertex array, arcs (cx, cy, R, phi0, sweep), total length."""
    pts: list[tuple[float, float]] = []
    arcs: list[tuple[float, float, float, float, float]] = []
    length = 0.0
    with path.open() as f:
        rows = list(csv.DictReader(f))
    for row in rows:
        x, y = float(row["x"]), float(row["y"])
        if row["step"] == "arc":
            cx, cy, sw = (
                float(row["center_x"]),
                float(row["center_y"]),
                float(row["sweep_radians"]),
            )
            px, py = pts[-1]
            R = math.hypot(px - cx, py - cy)
            R2 = math.hypot(x - cx, y - cy)
            assert abs(R - R2) < 1e-15, (path, R, R2)
            phi0 = math.atan2(py - cy, px - cx)
            end = (cx + R * math.cos(phi0 + sw), cy + R * math.sin(phi0 + sw))
            assert math.hypot(end[0] - x, end[1] - y) < 1e-15, (path, end, x, y)
            arcs.append((cx, cy, R, phi0, sw))
            length += R * sw
        elif row["step"] == "line":
            px, py = pts[-1]
            length += math.hypot(x - px, y - py)
        pts.append((x, y))
    return np.array(pts), arcs, length


def support(pts: np.ndarray, arcs, th: np.ndarray) -> np.ndarray:
    """h(th) = max over the curve of p . (cos th, sin th), vectorised in th."""
    c, s = np.cos(th), np.sin(th)
    h = (pts[:, 0:1] * c + pts[:, 1:2] * s).max(axis=0)
    for cx, cy, R, phi0, sw in arcs:
        # direction th inside the arc's angular range -> touches at R
        rel = np.mod(th - phi0, 2 * math.pi)
        inside = rel <= sw
        h = np.where(inside, np.maximum(h, cx * c + cy * s + R), h)
    return h


def width(pts, arcs, th):
    return support(pts, arcs, th) + support(pts, arcs, th + math.pi)


def ratio(pts, arcs, a: float, n: int = 400_000) -> tuple[float, float]:
    f = lambda t: np.maximum(width(pts, arcs, t), width(pts, arcs, t + a)) / math.sin(a)
    t = np.linspace(0.0, math.pi, n, endpoint=False)
    v = f(t)
    best, arg = float(v.min()), float(t[v.argmin()])
    # refine around the 40 smallest grid minima by ternary-free dense local grids
    idx = np.argsort(v)[:40]
    h = math.pi / n
    for i in idx:
        tt = np.linspace(t[i] - 2 * h, t[i] + 2 * h, 4001)
        vv = f(tt)
        if vv.min() < best:
            best, arg = float(vv.min()), float(tt[vv.argmin()])
    return best, arg


def main() -> int:
    ok = True
    for stem, e in E.items():
        path = ROUTE / "paths" / f"{stem}.csv"
        pts, arcs, L = load(path)
        a = math.radians(float(stem))
        # closure: path reflected? just report endpoints
        r, t = ratio(pts, arcs, a)
        r_shrunk, _ = ratio(
            pts * (1 - 1e-9),
            [
                (cx * (1 - 1e-9), cy * (1 - 1e-9), R * (1 - 1e-9), p, s)
                for cx, cy, R, p, s in arcs
            ],
            a,
        )
        good = (
            r >= 1 - 1e-12 and r_shrunk < 1 and abs(L - e) < 1e-14 * max(1, e) + 1e-15
        )
        ok &= good
        print(
            f"{stem:>6} deg: vertices {len(pts):4d} arcs {len(arcs):3d}  min ratio {r:.15f} at t={t:.6f}"
            f"  shrunk 1e-9: {r_shrunk:.12f}  length {L:.17f}  E {e:.17f}  diff {L - e:+.2e}  {'OK' if good else 'FAIL'}"
        )
    print("ALL PATHS OK" if ok else "SOME PATH FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
