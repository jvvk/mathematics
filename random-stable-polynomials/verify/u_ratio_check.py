"""Check of the ratio identity q_{n-1}/q_n = E U_n(p, r) (Proposition 7.1) for n = 2..8.

Samples Schur-stable monic B of degree n by rejection from Gaussian coefficients (eigenvalues of the companion
matrix), evaluates U_n at each sample, and compares 1/E[U_n] with the direct estimates of q_n/q_{n-1} quoted in
Section 7 (two million Gaussian polynomials per degree; the standard error of each direct ratio is computed
from the sampled q_n). A mismatch beyond four combined standard errors fails.
Run:  python3 -I u_ratio_check.py   (under a minute; fixed seed)
"""

from __future__ import annotations

import math
import sys

import numpy as np

RNG = np.random.default_rng(7)
DIRECT = {2: 0.6087, 3: 0.5655, 4: 0.5971, 5: 0.5748, 6: 0.5933, 7: 0.5748, 8: 0.5906}  # Section 7
# direct q_n estimates (recheck.py, 2,000,000 Gaussian polynomials per degree, independent per degree)
Q_DIRECT = {1: 0.499854, 2: 0.304284, 3: 0.172079, 4: 0.102747, 5: 0.059061, 6: 0.035043,
            7: 0.020142, 8: 0.011897}
N_DIRECT = 2_000_000


def direct_se(n: int) -> float:
    """Standard error of q_n/q_{n-1} from two independent binomial estimates, plus rounding to 4 places."""
    a, b = Q_DIRECT[n], Q_DIRECT[n - 1]
    rel = math.sqrt((1 - a) / (N_DIRECT * a) + (1 - b) / (N_DIRECT * b))
    return math.hypot(DIRECT[n] * rel, 5e-5)


def stable_monic(n: int, need: int) -> np.ndarray:
    """Rows are coefficients (leading first) of Schur-stable monic polynomials, Gaussian law conditioned."""
    out: list[np.ndarray] = []
    while sum(len(o) for o in out) < need:
        c = RNG.standard_normal((200_000, n + 1))
        m = np.zeros((len(c), n, n))
        m[:, 0, :] = -c[:, 1:] / c[:, [0]]
        m[:, np.arange(1, n), np.arange(n - 1)] = 1
        ok = np.abs(np.linalg.eigvals(m)).max(axis=1) < 1
        out.append(c[ok] / c[ok][:, [0]])
    return np.vstack(out)


def main() -> int:
    bad = 0
    for n in sorted(DIRECT):
        b = stable_monic(n, 40_000)
        bs = b[:, ::-1]
        t = bs[:, 0]  # t = B(0)
        fp = (b + bs) / (1 + t)[:, None]
        fm = (b - bs) / (1 - t)[:, None]
        p = (fp**2).sum(axis=1)
        r = (fm**2).sum(axis=1)
        dp, dm = n // 2 + 1, (n - 1) // 2 + 1
        lg = (
            math.log(2 * math.sqrt(math.pi))
            + math.lgamma(n / 2)
            - math.lgamma(dp / 2)
            - math.lgamma(dm / 2)
        )
        u = np.exp(lg + dp / 2 * np.log(p) + dm / 2 * np.log(r) - n / 2 * np.log(p + r))
        est = 1 / u.mean()
        se = u.std() / math.sqrt(len(u)) / u.mean() ** 2
        z = (est - DIRECT[n]) / math.hypot(se, direct_se(n))
        flag = "ok" if abs(z) < 4 else "FAIL"
        bad += flag == "FAIL"
        print(
            f"  n={n}: 1/E[U] {est:.4f} +- {se:.4f}   direct {DIRECT[n]:.4f}   z={z:+.2f} {flag}"
        )
    print("PASS" if bad == 0 else f"FAILED ({bad})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
