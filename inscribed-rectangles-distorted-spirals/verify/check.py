"""Numerical checks for "Inscribed rectangles at the quadratic variation threshold and on distorted spirals".

These checks illustrate and test the statements; the proofs are in the paper and the algebra is in lean/.
Each check prints PASS or FAIL; the script exits 1 on any FAIL. MUTANT=<n> plants an error (see MUTANTS);
`python3 check.py --mutants` first runs a control (no mutant: must print ALL PASS and exit 0), then every mutant;
a mutant counts as caught only if the run completes within the time limit, exits 1, prints its final FAILED
summary, and fails the check that the mutant targets. A timeout or crash is reported as inconclusive.

1. Lemma 2.1 and 2.2 on random points: diagonals equal, same midpoint, angle theta; alternating sum zero.
2. Lemma 2.3: the local inverse (SciPy fsolve) gives a theta-rectangle with the prescribed squared radii near 1.
3. Lemma 8.1 (cofactor): C(x,y) = 0 exactly when a, b, n(y) are parallel, on random and planted examples.
4. Equation (14): random (p, q, u, v, k) with a nonzero kernel vector satisfy (p+k^2 q)v + (1+k^2)pq u = 0.
5. Theorem 1.6 illustrated: theta-rectangles (theta = pi/3) on the image of r(t) = t^(-1/2) e(t) (not Liouville
   regular, Proposition 1.9) under the linear map diag(2, 1/2), in two tails (near t = 88 and t = 318), found by
   SciPy fsolve from starting guesses obtained by stepping theta from pi/2 to pi/3 and the distortion from 0 to 1
   (the intermediate solves are only a source of starting guesses and are not checked); each final solve must
   report convergence and pass the independent rectangle test. Also, this distorted spiral is not monotone in
   distance from 0. (The map p + v|p| of Figure 1 is checked in figs.py, not here.)
6. Theorem 1.3 illustrated, not proved: on the twisted discs (R = m^-2, N = m^3), for one sample pair per scale
   (two points one turn apart on a ray), the diameter of the turn between them divided by d^(2/5) stays within
   a factor 1.2 over m = 2..10, while with exponent alpha it would grow like m^(5 alpha - 2), so like m^(1/2) for alpha = 1/2; and N R^2 = 1/m.
   This samples one natural pair per scale; it is not a search for the worst pair.
7. Theorem 1.4 (second version): a band of N turns, angle increasing linearly by N as r decreases from R to R/2, changes
   G by int_R^{R/2} r^2 dphi = 7 N R^2 / 12 (quadrature, with the paper's slope dphi/dr = -2N/R), and identity (19) holds numerically for omega(d) = d^0.4 and omega(d) = d^(1/3) log(1/d)^(-1/2).
8. Remark 13.1: with N = 4^k and alternating signs, G computed exactly from its definition (rational arithmetic, piecewise
   linear angle with phi = 0 on the collar [1/2, 1]) changes across successive bands by +7/12 and -7/12 alternately.
9. Theorem 1.10, Case 1: the limiting alternating sum 1 - e^{-d/c} - e^{-2d/c}(1 - e^{-l/c}), l = d + 3d^2/2, is positive
   for c = 1 and negative for c = 2, and agrees with (2/c^2 - 3/(2c)) d^2 within 2 d^3, at 200 sample values of d in
   [0.001, 0.1] (a sample, not a proof; the paper proves the expansion).
10. Lemma 14.1 illustrated: the reflection identity F(2b-d) - F(2a-c) = h holds for affine and logarithmic profiles
   on random equal-height passages and fails for a quadratic one.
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
           4: ("theta-rectangle residual uses wrong angle", "Theorem 1.6: pi/3-rectangle"),
           5: ("subarc exponent 1/2", "Theorem 1.3: sample ratio"),
           6: ("band mass 7/24 in place of 7/12", "Theorem 1.4: band mass"),
           7: ("alternating increments use N = 2^k", "Remark 13.1"),
           8: ("l = d + d^2/2 in the sign switch", "Theorem 1.10: sign switch"),
           9: ("reflection uses 2a + c", "Lemma 14.1"),
           10: ("windings all of one sign", "Remark 13.1"),
           11: ("band slope with the wrong sign", "Theorem 1.4: band mass")}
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
    det_worst = 0.0
    for _ in range(3000):
        k, p, q, u, v = rng.uniform(0.2, 3), *rng.normal(size=4)
        M = np.array([[-k * (v + p * u), -p], [(v + q * u) / k, -q]])
        # choose q so that the system is singular, then test (14)
        # det = kq(v+pu) + p(v+qu)/k = 0  =>  q (k(v+pu) + p u / k) = -p v / k
        den = k * (v + p * u) + p * u / k
        if abs(den) < 1e-3:
            continue
        q = -p * v / k / den
        M = np.array([[-k * (v + p * u), -p], [(v + q * u) / k, -q]])
        det_worst = max(det_worst, abs(np.linalg.det(M)))
        worst = max(worst, abs((p + k * k * q) * v + (1 + k * k) * p * q * u))
    report("Equation (14): the constructed systems are singular", det_worst < 1e-9, f"max |det| {det_worst:.1e}")
    report("Equation (14) on 3000 singular systems", worst < 1e-9, f"max residual {worst:.1e}")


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
        for s in np.linspace(0, 1, 60)[:-1]:
            times = fsolve(rect_residual, times, args=(math.pi / 3, s), xtol=1e-13)
        # final solve: must converge, and the result is then tested independently
        times, _, ier, _ = fsolve(rect_residual, times, args=(math.pi / 3, 1.0), xtol=1e-13, full_output=True)
        if ier != 1:
            ok = False
        pts = [spiral_point(t, 1.0) for t in times]
        res = is_theta_rectangle(pts, math.pi / 3)
        ok = ok and res < 1e-11 and min(times) > t0 - 1
        diag = abs(pts[2] - pts[0])
        results.append((t0, times, res, ok, diag))
    tt = np.linspace(80, 400, 200001)
    d = np.array([abs(spiral_point(t, 1.0)) for t in tt])
    nonmono = bool(np.any(np.diff(d) > 0))
    for t0, times, res, ok, diag in results:
        report(f"Theorem 1.6: pi/3-rectangle on diag(2,1/2)(t^-1/2 e(t)) near t = {t0:.0f}", ok,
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


def check_sharp() -> None:
    """Theorem 1.4: band mass and identity (19)."""
    from scipy.integrate import quad
    worst = 0.0
    for N in (1, 3, 17):
        for R in (1.0, 0.25, 2.0 ** -7):
            dphi = (1 if MUTANT == 11 else -1) * N / (R / 2)  # phi increases by N as r decreases from R to R/2
            mass, _ = quad(lambda r: r * r * dphi, R, R / 2)  # change of G across the band, from R inwards
            const = 7 / 24 if MUTANT == 6 else 7 / 12
            worst = max(worst, abs(mass - const * N * R * R) / (N * R * R))
    report("Theorem 1.4: band mass int r^2 dphi = 7 N R^2/12", worst < 1e-12, f"max rel err {worst:.1e}")
    from scipy.optimize import brentq
    # both sides of (19) in logarithmic variables d = e^-x, s = e^-y, where quad is accurate
    for name, logom in (("d^0.4", lambda x: -0.4 * x),
                        ("d^(1/3) log^-1/2", lambda x: -x / 3 - 0.5 * math.log(x))):
        x0 = math.log(100.0)  # d0 = 0.01
        lhs, _ = quad(lambda x: math.exp(3 * logom(x) + x), x0, math.inf, limit=500)
        y0 = -logom(x0)

        def xof(y: float) -> float:  # m(e^-y) = e^-x, i.e. logom(x) = -y
            return brentq(lambda x: logom(x) + y, x0 * (1 - 1e-12), max(1e6, 20 * y))
        rhs, _ = quad(lambda y: 3 * (math.exp(xof(y) - 3 * y) - math.exp(x0 - 3 * y)), y0, math.inf, limit=500)
        rel = abs(lhs - rhs) / abs(lhs)
        report(f"Theorem 1.4: identity (19) for omega = {name}", rel < 1e-6, f"lhs {lhs:.6g} rhs {rhs:.6g}")

def check_alternating() -> None:
    """Remark 13.1: exact band increments of G for N = 4^k."""
    from fractions import Fraction
    K = 11
    radii = [Fraction(1, 2 ** k) for k in range(1, K + 2)]  # band k is [radii[k], radii[k-1]], k = 1..K
    phis = [Fraction(0)]  # phi = 0 on the collar [1/2, 1], so phi(1/2) = 0
    for k in range(1, K + 1):
        N = 2 ** k if MUTANT == 7 else 4 ** k
        phis.append(phis[-1] + (1 if MUTANT == 10 else (-1) ** k) * N)  # linear in r on the band, total change (-1)^k N inwards

    def integral_2s_phi(a: Fraction, b: Fraction, pa: Fraction, pb: Fraction) -> Fraction:
        # int_a^b 2 s phi(s) ds for phi linear from pa at a to pb at b, a < b
        m = (pb - pa) / (b - a)
        return pa * (b * b - a * a) + m * (Fraction(2, 3) * (b ** 3 - a ** 3) - a * (b * b - a * a))

    G = [Fraction(0)]  # G(r) = r^2 phi(r) - (1/2)^2 phi(1/2) - int_{1/2}^r 2 s phi(s) ds
    acc = Fraction(0)
    for k in range(1, K + 1):
        acc += integral_2s_phi(radii[k], radii[k - 1], phis[k], phis[k - 1])
        G.append(radii[k] ** 2 * phis[k] + acc)
    incs = [G[k] - G[k - 1] for k in range(1, K + 1)]
    ok = all(abs(x) == Fraction(7, 12) for x in incs) and all(x * y < 0 for x, y in zip(incs, incs[1:]))
    report("Remark 13.1: band increments of G are +-7/12, alternating in sign", ok,
           f"first increments {', '.join(str(x) for x in incs[:3])}")


def check_sign_switch() -> None:
    """Theorem 1.10, Case 1: opposite limiting signs at rates c = 1 and c = 2."""
    ok = True
    worst = 0.0
    for d in np.linspace(1e-3, 0.1, 200):
        l = d + (0.5 if MUTANT == 8 else 1.5) * d * d
        vals = [1 - math.exp(-d / c) - math.exp(-2 * d / c) * (1 - math.exp(-l / c)) for c in (1, 2)]
        ok = ok and vals[0] > 0 > vals[1]
        for c, v in zip((1, 2), vals):
            worst = max(worst, abs(v - (2 / c ** 2 - 1.5 / c) * d * d) / d ** 3)
    report("Theorem 1.10: sign switch positive at c=1, negative at c=2", ok)
    report("Theorem 1.10: expansion (2/c^2 - 3/(2c)) d^2 + O(d^3)", worst < 2.0, f"max |err|/d^3 {worst:.2f}")


def check_reflection() -> None:
    """Lemma 14.1 illustrated on explicit monotone profiles."""
    def passage(F, Finv, a, h):
        return a, Finv(F(a) + h)
    profiles = {"affine": (lambda v: 2 - 3 * v, lambda y: (2 - y) / 3),
                "log": (lambda v: 1 + 2 * math.log(v + 5), lambda y: math.exp((y - 1) / 2) - 5)}
    ok = True
    for name, (F, Finv) in profiles.items():
        for _ in range(200):
            a, c = rng.uniform(-1, 1, 2)
            h = rng.uniform(-0.3, 0.3)
            if abs(h) < 1e-3:
                continue
            a, b = passage(F, Finv, a, h)
            c, d = passage(F, Finv, c, h)
            refl = F(2 * b - d) - F((2 * a + c) if MUTANT == 9 else (2 * a - c))
            ok = ok and abs(refl - h) < 1e-9
    report("Lemma 14.1: identity holds for affine and logarithmic profiles", ok)
    F = lambda v: -(v + 2) ** 2
    Finv = lambda y: math.sqrt(-y) - 2
    a, c, h = 0.1, 0.5, -0.4
    b, d = Finv(F(a) + h), Finv(F(c) + h)
    report("Lemma 14.1: identity fails for a quadratic profile", abs(F(2 * b - d) - F(2 * a - c) - h) > 1e-3)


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
    check_sharp()
    check_alternating()
    check_sign_switch()
    check_reflection()
    print("ALL PASS" if not FAILS else f"FAILED: {FAILS}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
