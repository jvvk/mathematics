"""Figure data for the paper (TikZ coordinate files in ../paper/figs/).

Figure 1: a square on the spiral r(t) = (1+t)^(-1/2) e(t), found with SciPy's fsolve (MINPACK's hybrid
quasi-Newton method), then followed by continuation as the spiral is distorted by H(p) = p + s v |p|
(v = (0.4, 0)) from s = 0 to s = 1. The script checks, with explicit tests that exit nonzero on failure (not
assert statements, which `python -O` removes): every solver step reported convergence (ier == 1) with a finite residual below 1e-11;
the final four points form a square to 1e-12 (equal sides, equal diagonals); they lie on four different turns
of the spiral and the shorter diagonal exceeds 0.05, so the square is not degenerate; the points are on the
distorted spiral by construction; and the distorted spiral is not monotone in distance from its limit point,
while the undistorted one is.

Figure 3: the twisted-disk curve of Section 5 with small, visible parameters (R_k = 0.18 * 2^(-k), N_k = 2+k).
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.optimize import fsolve

OUT = Path(__file__).resolve().parent.parent / "paper" / "figs"
V = np.array([0.4, 0.0])


def spiral(t: np.ndarray | float, s: float) -> np.ndarray:
    """Point(s) of H_s(r(t) e(t)) with r(t) = (1+t)^(-1/2), H_s(p) = p + s V |p|."""
    t = np.asarray(t, dtype=float)
    r = (1.0 + t) ** -0.5
    p = np.stack([r * np.cos(2 * np.pi * t), r * np.sin(2 * np.pi * t)], axis=-1)
    return p + s * np.outer(r, V).reshape(p.shape)


def square_residual(times: np.ndarray, s: float) -> np.ndarray:
    """Four points in cyclic order P1..P4 form a square iff P1+P3 = P2+P4 and P2-P4 = J(P1-P3)... up to orientation.
    We use: z = A y + B x, w = B y + A x with theta = pi/2 (k = 1), x = P1, y = P3, z = P2, w = P4."""
    x, z, y, w = (complex(*spiral(t, s)) for t in times)
    k = 1.0
    A = 1 / (1 + 1j * k)
    B = 1j * k / (1 + 1j * k)
    e1 = z - (A * y + B * x)
    e2 = w - (B * y + A * x)
    return np.array([e1.real, e1.imag, e2.real, e2.imag])


def require(ok: bool, what: str) -> None:
    """Explicit check that survives python -O: print the failure and exit 1."""
    if not ok:
        print(f"FAIL  {what}")
        sys.exit(1)


def solve_square() -> tuple[np.ndarray, float]:
    t0 = 26.5957
    guess = np.array([t0, t0 + 4 + 0.219463, t0 + 22 + 0.480260, t0 + 12 + 0.766537])
    times = guess
    for s in np.linspace(0.0, 1.0, 41):
        times, _info, ier, msg = fsolve(square_residual, times, args=(s,), xtol=1e-13, full_output=True)
        res = np.max(np.abs(square_residual(times, s)))
        require(bool(np.all(np.isfinite(times))) and np.isfinite(res), f"finite solution at s = {s:.3f}")
        require(ier == 1, f"solver converged at s = {s:.3f} (ier {ier}: {msg})")
        require(res < 1e-11, f"solver residual {res:.1e} at s = {s:.3f}")
    res = np.max(np.abs(square_residual(times, 1.0)))
    require(res < 1e-12, f"final residual {res:.1e}")
    pts = [complex(*spiral(t, 1.0)) for t in times]
    sides = [abs(pts[(i + 1) % 4] - pts[i]) for i in range(4)]
    diags = [abs(pts[2] - pts[0]), abs(pts[3] - pts[1])]
    require(max(sides) - min(sides) < 1e-12 and abs(diags[0] - diags[1]) < 1e-12, "equal sides and diagonals")
    turns = {int(np.floor(t)) for t in times}
    require(len(turns) == 4, f"four different turns (got {sorted(turns)})")
    require(min(diags) > 0.05, f"nondegenerate square (shorter diagonal {min(diags):.3g})")
    return times, sides[0]


def radial_nonmonotone(s: float = 1.0) -> bool:
    t = np.linspace(20, 60, 40001)
    d = np.linalg.norm(spiral(t, s), axis=1)
    return bool(np.any(np.diff(d) > 0))


def write_path(name: str, pts: np.ndarray, scale: float) -> None:
    coords = " ".join(f"({x*scale:.4f},{y*scale:.4f})" for x, y in pts)
    (OUT / name).write_text(f"\\draw[spiralline] plot coordinates {{{coords}}};\n")


def twisted_disk_curve() -> np.ndarray:
    """Top side of [-1,5]x[-2,0] analogue, rescaled: points along y = 0 from x = -0.05 to 1, with disks
    centred at c_k = 4 sum_{j>k} R_j + 2 R_k twisted by psi_k."""
    K = range(1, 6)
    R = {k: 0.18 * 2.0 ** (-k) for k in K}
    N = {k: 2 + k for k in K}
    c = {k: 4 * sum(R[j] for j in K if j > k) + 2 * R[k] for k in K}
    xs = np.concatenate([np.linspace(-0.05, 1.0, 200001)])
    pts = []
    for x in xs:
        p = complex(x, 0.0)
        for k in K:
            if abs(x - c[k]) <= R[k]:
                s = abs(x - c[k])
                psi = 2 * np.pi * N[k] * min(1.0, 2 * (1 - s / R[k]))
                p = c[k] + (p - c[k]) * np.exp(1j * psi)
        pts.append((p.real, p.imag))
    return np.array(pts)


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    times, side = solve_square()
    require(radial_nonmonotone(1.0) and not radial_nonmonotone(0.0),
            "distorted spiral non-monotone in |.|, undistorted monotone")
    sc = 6.0
    t = np.linspace(2.0, 56.0, 7000)
    write_path("fig1-spiral.tex", spiral(t, 1.0), sc)
    write_path("fig1-spiral0.tex", spiral(t, 0.0), sc)
    sq = spiral(times, 1.0) * sc
    (OUT / "fig1-square.tex").write_text(
        "\\draw[sq] " + " -- ".join(f"({x:.4f},{y:.4f})" for x, y in sq) + " -- cycle;\n"
        + "".join(f"\\fill[sqdot] ({x:.4f},{y:.4f}) circle (1.6pt);\n" for x, y in sq))
    curve = twisted_disk_curve()
    keep = curve[:: 40]
    write_path("fig3-curve.tex", keep, 10.0)
    print("square times (turns):", " ".join(f"{x:.6f}" for x in times))
    print(f"side {side:.6f}; residual < 1e-12; distorted spiral non-monotone in |.|: True")


if __name__ == "__main__":
    main()
