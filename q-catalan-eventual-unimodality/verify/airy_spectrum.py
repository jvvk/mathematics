"""Floating-point diagnostics for the remark in the proof section of Theorem 6.2 (Airy asymptotics of the tilted Jacobi operator).

    python3 airy_spectrum.py

The transfer operator for the tilt q = e^{-s} is the Jacobi matrix with zero diagonal and off-diagonal entries
e^{-sk/2}, k = 0, 1, 2, ..., truncated at H = 60 s^{-1/3} + 50 rows. The top eigenvector lives on heights of order s^{-1/3} and
decays like an Airy function beyond them: at s = 1e-5 its last entry is about 1e-45, and H = 90 s^{-1/3} + 50 gives
the same digits. The matrix is bipartite, so its spectrum is symmetric about 0 and the two largest
eigenvalues are lambda_1 > lambda_2. Printed for each s:

    (2 - lambda_1)/s^{2/3}  -> a_1 = 2.3381...   (first zero of Ai, negated)
    (2 - lambda_2)/s^{2/3}  -> a_2 = 4.0879...
    u_0^2 / s               -> 1                  (u the unit top eigenvector)
    s^{1/3} mu              -> A = 2 a_1 / 3      (mu = -d(2 log lambda_1)/ds, by a central difference)

These are diagnostics, not certified enclosures; the paper's proofs do not use them. The script exits nonzero if
the values at s = 1e-5 differ from those quoted in the paper. Needs numpy and scipy.
"""

from __future__ import annotations

import sys

import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.special import ai_zeros

QUOTED = {"l1": 2.3053, "l2": 4.0540, "u0": 0.99928, "mu": 1.5265}  # paper, s = 1e-5


def top_two(s: float) -> tuple[float, float, np.ndarray]:
    """lambda_1, lambda_2 and the unit eigenvector of lambda_1 for the truncated tilted Jacobi matrix."""
    h = int(60 / s ** (1 / 3)) + 50
    off = np.exp(-s * np.arange(h - 1) / 2)
    w, v = eigh_tridiagonal(np.zeros(h), off, select="i", select_range=(h - 2, h - 1))
    return float(w[1]), float(w[0]), v[:, 1]


def main() -> None:
    a1, a2 = (-ai_zeros(2)[0]).tolist()
    print(f"a1 = {a1:.4f}, a2 = {a2:.4f}, A = 2 a1/3 = {2 * a1 / 3:.4f}")
    for s in (1e-2, 1e-3, 1e-4, 1e-5):
        l1, l2, u = top_two(s)
        d = 1e-3 * s
        mu = -(2 * np.log(top_two(s + d)[0]) - 2 * np.log(top_two(s - d)[0])) / (2 * d)
        e = s ** (1 / 3)
        vals = {
            "l1": (2 - l1) / e**2,
            "l2": (2 - l2) / e**2,
            "u0": u[0] ** 2 / s,
            "mu": e * mu,
        }
        print(
            f"s = {s:g}: (2-l1)/s^(2/3) = {vals['l1']:.4f}, (2-l2)/s^(2/3) = {vals['l2']:.4f}, "
            f"u0^2/s = {vals['u0']:.5f}, s^(1/3) mu = {vals['mu']:.4f}"
        )
    bad = [
        k
        for k, q in QUOTED.items()
        if abs(vals[k] - q) > 1.5 * 10 ** -(len(str(q).split(".")[1]))
    ]
    if bad:
        sys.exit(f"FAIL: values at s = 1e-5 differ from the paper: {bad}")
    print("PASS: the values at s = 1e-5 agree with those quoted in the paper")


if __name__ == "__main__":
    main()
