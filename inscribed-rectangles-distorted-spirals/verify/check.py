"""Numerical checks for "Inscribed rectangles at the quadratic variation threshold and on distorted spirals".

These checks illustrate and test the statements; the proofs are in the paper and the algebra is in lean/.
Each check prints PASS or FAIL; the script exits 1 on any FAIL. MUTANT=<n> plants an error (see MUTANTS);
`python3 check.py --mutants` first runs a control (no mutant: must print ALL PASS and exit 0), then every mutant;
a mutant counts as caught only if the run completes within the time limit, exits 1, prints its final FAILED
summary, and fails the check that the mutant targets. A timeout or crash is reported as inconclusive.

1. Lemma 2.1 and 2.2 on random points: diagonals equal, same midpoint, angle theta; alternating sum zero.
2. Lemma 2.3: the local inverse (SciPy fsolve) gives a theta-rectangle with the prescribed squared radii near 1.
3. Lemma 8.1 (cofactor): C(x,y) = 0 exactly when a, b, n(y) are parallel, on random and planted examples.
4. Equation (13): random (p, q, u, v, k) with a nonzero kernel vector satisfy (p+k^2 q)v + (1+k^2)pq u = 0.
5. Theorem 1.5 illustrated: theta-rectangles (theta = pi/3) on the image of r(t) = t^(-1/2) e(t) (not Liouville
   regular, Proposition 1.8) under the linear map diag(2, 1/2), in two tails (near t = 88 and t = 318), by
   continuation from a square on the undistorted spiral; and this distorted spiral is not monotone in distance
   from 0. (The map p + v|p| of Figure 1 is checked in figs.py, not here.)
6. Theorem 1.3 illustrated, not proved: on the twisted discs (R = m^-2, N = m^3), for one sample pair per scale
   (two points one turn apart on a ray), the diameter of the turn between them divided by d^(2/5) stays within
   a factor 1.2 over m = 2..10, while with exponent alpha it would grow like m^(5 alpha - 2), so like m^(1/2) for alpha = 1/2; and N R^2 = 1/m.
   This samples one natural pair per scale; it is not a search for the worst pair.
"""
from __future__ import annotations

import math
import os
import subprocess
import sys

import warnings

import numpy as np
from scipy.optimize import fsolve

warnings.filterwarnings("ignore", category=RuntimeWarning)

MUTANT = int(os.environ.get("MUTANT", "0"))
# mutant number -> (description, name prefix of the check it must make fail)
MUTANTS = {1: ("vertex formula uses B for both", "Lemmas 2.1, 2.2"),
           2: ("alternating sum sign", "Lemmas 2.1, 2.2"),
           3: ("cofactor test ignores b", "Lemma 8.1"),
           4: ("theta-rectangle residual uses wrong angle", "Theorem 1.5: pi/3-rectangle"),
           5: ("subarc exponent 1/2", "Theorem 1.3: sample ratio")}
MUTANT_TIMEOUT = 600
FAILS: list[str] = []
rng = np.random.default_rng(20261213)


def report(name: str, ok: bool, detail: str = "") -> None:
    print(f"{'PASS' if ok else 'FAIL'}  {name}  {detail}")
    if not ok:
        FAILS.append(name)


def AB(theta: float) -> tuple[complex, complex]:
    k = math.tan(theta / 2)
    A = 1 / (1 + 1j * k)
    B = 1j * k / (1 + 1j * k)
    if MUTANT == 1:
        A = B
    return A, B


def check_rectangles() -> None:
    worst = 0.0
    for _ in range(2000):
        theta = rng.uniform(0.05, math.pi - 0.05)
        x, y = complex(*rng.normal(size=2)), complex(*rng.normal(size=2))
        A, B = AB(theta)
        z, w = A * y + B * x, B * y + A * x
        ang = abs(np.angle((z - w) / (y - x)))
        worst = max(worst, abs(x + y - z - w), abs(abs(y - x) - abs(z - w)), abs(ang - theta))
        alt = abs(x) ** 2 - abs(z) ** 2 + abs(y) ** 2 - abs(w) ** 2
        if MUTANT == 2:
            alt = abs(x) ** 2 - abs(z) ** 2 + abs(y) ** 2 + abs(w) ** 2
        worst = max(worst, abs(alt))
    report("Lemmas 2.1, 2.2 on 2000 random rectangles", worst < 1e-12, f"max error {worst:.1e}")


def check_local_geometry() -> None:
    worst = 0.0
    for theta in (0.3, 1.0, math.pi / 2, 2.5):
        e = complex(math.cos(theta), math.sin(theta))
        for _ in range(50):
            s2, s3 = 1 + rng.uniform(-0.02, 0.02, size=2)

            def eqs(v: np.ndarray) -> list[float]:
                m, h = complex(v[0], v[1]), v[2]
                return [abs(m + h) ** 2 - 1, abs(m + h * e) ** 2 - s2, abs(m - h) ** 2 - s3]

            v = fsolve(eqs, [0.0, 0.0, 1.0], xtol=1e-14)
            m, h = complex(v[0], v[1]), v[2]
            w = [m + h, m + h * e, m - h, m - h * e]
            s4 = abs(w[3]) ** 2
            p = [(np.angle(wj / w[0]) / (2 * math.pi)) % 1 for wj in w[1:]]
            ok_p = all(0 < pj < 1 for pj in p)
            worst = max(worst, max(abs(x) for x in eqs(v)), abs(s4 - (1 + s3 - s2)), 0 if ok_p else 1)
    report("Lemma 2.3: local inverse, s4 = 1 + s3 - s2, angles in (0,1)", worst < 1e-10, f"max error {worst:.1e}")


def cofactor(ny: np.ndarray, a: np.ndarray, b: np.ndarray, k: float) -> np.ndarray:
    """C(x, y): cofactor vector of the first row (n(x), 0) in the 4x4 matrix of the forms (Lemma 8.1)."""
    Jt = np.array([[0.0, 1.0], [-1.0, 0.0]])  # row vector r -> r J, with J = [[0,-1],[1,0]]
    rows = [np.concatenate([np.zeros(2), ny]),
            np.concatenate([k * a @ np.array([[0, -1], [1, 0]]), a]),
            np.concatenate([-(1 / k) * b @ np.array([[0, -1], [1, 0]]), b])]
    if MUTANT == 3:
        rows[2] = rows[1]
    M3 = np.array(rows)
    out = np.zeros(2)
    for i in range(2):
        e = np.zeros(4); e[i] = 1.0
        out[i] = np.linalg.det(np.vstack([e, M3]))
    _ = Jt
    return out


def check_cofactor() -> None:
    bad = 0
    for _ in range(3000):
        k = rng.uniform(0.1, 5)
        ny = rng.normal(size=2)
        a, b = rng.normal(size=2), rng.normal(size=2)
        nonpar = np.linalg.norm(cofactor(ny, a, b, k)) > 1e-9
        par = np.linalg.norm(cofactor(ny, 2.3 * ny, -0.7 * ny, k)) < 1e-12
        bad += (not nonpar) + (not par)
    report("Lemma 8.1: C = 0 iff a, b, n(y) parallel (3000 cases each way)", bad == 0, f"{bad} failures")


def check_det_identity() -> None:
    worst = 0.0
    for _ in range(3000):
        k, p, q, u, v = rng.uniform(0.2, 3), *rng.normal(size=4)
        M = np.array([[-k * (v + p * u), -p], [(v + q * u) / k, -q]])
        # choose q so that the system is singular, then test (13)
        # det = kq(v+pu) + p(v+qu)/k = 0  =>  q (k(v+pu) + p u / k) = -p v / k
        den = k * (v + p * u) + p * u / k
        if abs(den) < 1e-3:
            continue
        q = -p * v / k / den
        M = np.array([[-k * (v + p * u), -p], [(v + q * u) / k, -q]])
        assert abs(np.linalg.det(M)) < 1e-9
        worst = max(worst, abs((p + k * k * q) * v + (1 + k * k) * p * q * u))
    report("Equation (13) on 3000 singular systems", worst < 1e-9, f"max residual {worst:.1e}")


def spiral_point(t: float, s: float) -> complex:
    r = t ** -0.5
    z = r * complex(math.cos(2 * math.pi * t), math.sin(2 * math.pi * t))
    return complex((1 + s) * z.real, z.imag / (1 + s))


def rect_residual(times: np.ndarray, theta: float, s: float) -> np.ndarray:
    x, z, y, w = (spiral_point(t, s) for t in times)
    A, B = AB(theta + 0.01 if MUTANT == 4 else theta)
    e1, e2 = z - (A * y + B * x), w - (B * y + A * x)
    return np.array([e1.real, e1.imag, e2.real, e2.imag])


def is_theta_rectangle(pts: list[complex], theta: float) -> float:
    """Independent geometric test: equal diagonals, common midpoint, angle between diagonals theta.
    Returns the largest violation."""
    x, z, y, w = pts
    d1, d2 = y - x, w - z
    ang = abs(np.angle(d1 / d2))
    ang = min(ang, math.pi - ang)
    target = min(theta, math.pi - theta)
    return max(abs(abs(d1) - abs(d2)), abs((x + y) / 2 - (z + w) / 2), abs(ang - target))


def check_distorted_spiral() -> None:
    results = []
    for t0, K, G in ((88.0, 8, 24), (318.0, 16, 48)):
        # undistorted square of r(t) = t^-1/2 near the round-1 configuration, then theta -> pi/3, then distort
        guess = np.array([t0 + 0.6, t0 + 0.6 + K + 0.22, t0 + 0.6 + G + K + 6 + 0.48, t0 + 0.6 + G + 0.77])
        times = guess
        ok = True
        for theta in np.linspace(math.pi / 2, math.pi / 2, 1):
            times = fsolve(rect_residual, times, args=(theta, 0.0), xtol=1e-13)
        for theta in np.linspace(math.pi / 2, math.pi / 3, 40):
            times = fsolve(rect_residual, times, args=(theta, 0.0), xtol=1e-13)
        for s in np.linspace(0, 1, 60):
            times = fsolve(rect_residual, times, args=(math.pi / 3, s), xtol=1e-13)
        pts = [spiral_point(t, 1.0) for t in times]
        res = is_theta_rectangle(pts, math.pi / 3)
        ok = res < 1e-11 and min(times) > t0 - 1
        diag = abs(pts[2] - pts[0])
        results.append((t0, times, res, ok, diag))
    tt = np.linspace(80, 400, 200001)
    d = np.array([abs(spiral_point(t, 1.0)) for t in tt])
    nonmono = bool(np.any(np.diff(d) > 0))
    for t0, times, res, ok, diag in results:
        report(f"Theorem 1.5: pi/3-rectangle on diag(2,1/2)(t^-1/2 e(t)) near t = {t0:.0f}", ok,
               f"times {' '.join(f'{x:.5f}' for x in times)}, residual {res:.1e}, diagonal {diag:.4f}")
    report("diag(2,1/2) image of t^-1/2 e(t) is not monotone in distance from 0", nonmono)


def diameter(pts: np.ndarray) -> float:
    """Euclidean diameter of a finite set of complex points (all pairs)."""
    return float(np.max(np.abs(pts[:, None] - pts[None, :])))


def check_twisted() -> None:
    """One sample pair per scale: two points on one coil, on the same ray, one turn apart. Their distance is one turn
    pitch R/(2N) and the arc between them is a whole turn. With alpha = 2/5 the ratio diam / d^alpha stays bounded
    across scales (R/N = R^(5/2)); with exponent alpha it grows like m^(5 alpha - 2), like m^(1/2) for the mutant's alpha = 1/2. This illustrates the scaling
    behind Theorem 1.3; it does not search for the worst pair."""
    alpha = 0.4 if MUTANT != 5 else 0.5
    ratios = []
    for m in range(2, 11):
        R, N = m ** -2.0, float(m ** 3)
        s0 = 0.75 * R
        # psi(s) = 2 pi N * 2 (1 - s/R) on [R/2, R]: one full turn back is s1 = s0 - R/(2N)
        s1 = s0 - R / (2 * N)
        ss = np.linspace(s1, s0, 1601)
        pts = ss * np.exp(1j * 2 * math.pi * N * 2 * (1 - ss / R))
        d = abs(pts[-1] - pts[0])
        diam = diameter(pts)
        ratios.append(diam / d ** alpha)
    spread = max(ratios) / min(ratios)
    report("Theorem 1.3: sample ratio diam/d^(2/5) within a factor 1.2 over m = 2..10", spread < 1.2,
           f"ratios {min(ratios):.3f} to {max(ratios):.3f}")
    ok = all(abs(m ** 3 * (m ** -2.0) ** 2 - 1 / m) < 1e-15 for m in range(2, 200))
    report("Theorem 1.3: N_m R_m^2 = 1/m", ok)


def run_once(mutant: int) -> tuple[str, int, str]:
    """Run this script with MUTANT=mutant; return (status, exit code, stdout), status 'done' or 'timeout'."""
    env = dict(os.environ, MUTANT=str(mutant))
    try:
        proc = subprocess.run([sys.executable, __file__], env=env, capture_output=True, text=True,
                              timeout=MUTANT_TIMEOUT)
    except subprocess.TimeoutExpired:
        return "timeout", -1, ""
    return "done", proc.returncode, proc.stdout


def run_mutants() -> int:
    status, code, out = run_once(0)
    lines = out.strip().splitlines()
    control_ok = status == "done" and code == 0 and lines and lines[-1] == "ALL PASS"
    print(f"control (no mutant): {'ALL PASS' if control_ok else 'FAILED'}")
    if not control_ok:
        print("mutants: inconclusive (control failed)")
        return 1
    bad = []
    for k, (desc, target) in MUTANTS.items():
        status, code, out = run_once(k)
        lines = out.strip().splitlines()
        if status != "done" or not lines or not lines[-1].startswith("FAILED: "):
            verdict = "inconclusive (timeout or crash)"
        elif code == 1 and any(l.startswith(f"FAIL  {target}") for l in lines):
            verdict = "caught"
        else:
            verdict = "SURVIVED"
        print(f"mutant {k} ({desc}): {verdict}")
        if verdict != "caught":
            bad.append(k)
    print("mutants: all caught" if not bad else f"mutants: not caught {bad}")
    return 1 if bad else 0


def main() -> int:
    if "--mutants" in sys.argv:
        return run_mutants()
    check_rectangles()
    check_local_geometry()
    check_cofactor()
    check_det_identity()
    check_distorted_spiral()
    check_twisted()
    print("ALL PASS" if not FAILS else f"FAILED: {FAILS}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
