"""Recompute the numbers quoted in the paper from formulas (simulate.py checks the simulated ones), and the curves of Figure 2, and compare them with the text.

Shares no code with the other scripts and uses none of the paper's solved formulas. The sizes of a component are followed by a
linear system (the forward equations, cut off at K members); R_ind and R_gr come from its solutions.
"""
import re
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import solve_banded
from scipy.optimize import brentq

K = 1500
PAPER = Path(__file__).resolve().parent.parent / "paper"


def laplace(b: float, g: float, d: float, x: float) -> np.ndarray:
    """v_k = integral of exp(-xt) P_k(t), k = 1..K."""
    k = np.arange(1, K + 1)
    band = np.zeros((3, K))
    band[0, 1:] = -g * k[1:]
    band[1] = x + k * (b + g + d)
    band[2, :-1] = -b * k[:-1]
    rhs = np.zeros(K)
    rhs[0] = 1
    return k * solve_banded((1, 1), band, rhs)  # returns a_k = k v_k


def r_ind(be: float, g: float, d: float, p: float) -> float:
    a = laplace(be * p, g, d, 0.0).sum()  # mean total infectious time of a component
    return be * a / (1 + be * p * a)


def r_printed(be: float, g: float, d: float, p: float) -> float:
    b = be * p
    events = (b + g + d) * laplace(b, g, d, 0.0).sum()  # expected number of events other than unreportable infections
    mu = 1 + b / (b + g) * events
    return (mu - 1 + be * (1 - p) / (b + g + d) * events) / mu


def r_growth(be: float, g: float, d: float, p: float) -> tuple[float, float]:
    b = be * p

    def excess(x: float) -> float:
        return be * (1 - p) * laplace(b, g, d, x).sum() - 1

    low = 0.0
    while excess(low) < 0:  # walk down to the first sign change
        low -= 0.001 * (b + g + d)
    alpha = brentq(excess, low, max(be, low + 1), xtol=1e-13)
    a = laplace(b, g, d, alpha)
    k = np.arange(1, K + 1)
    norm = 1 + b * a.sum()

    def rhs(_t: float, y: np.ndarray) -> list[float]:  # y = g, log h, integral of S
        s = np.exp(y[1]) * (1 + b * np.sum(a * y[0] ** k)) / norm
        return [b * y[0] ** 2 - (b + g + d) * y[0] + g, -(g + d) - b * (1 - y[0]), s]

    sol = solve_ivp(rhs, (0, 45 / (g + d)), [1.0, 0.0, 0.0], rtol=1e-9, atol=1e-12, method="LSODA")
    if not (sol.success and np.isfinite(sol.y).all() and abs(excess(alpha)) < 1e-6):
        sys.exit(f"FAIL solver at {(be, g, d, p)}: {sol.message}")
    return alpha, be * sol.y[2, -1]


def main() -> None:
    tex = re.sub(r"\s+", " ", (PAPER / "tracing.tex").read_text())
    checks: list[tuple[str, str, float]] = []

    def quote(name: str, pattern: str, *values: float) -> None:
        found = re.findall(pattern, tex)
        if len(found) != 1:
            sys.exit(f"FAIL {name}: the sentence was found {len(found)} times")
        got = found[0] if isinstance(found[0], tuple) else (found[0],)
        checks.extend((name, g, v) for g, v in zip(got, values, strict=True))

    num = r"(\d*\.\d+)"
    quote("printed formula", rf"printed formula gives \${num}\$ at \$p=0\.001\$ and \${num}\$ at \$p=0\.3\$",
          r_printed(1, 1, 1, 0.001), r_printed(1, 1, 1, 0.3))
    big = r_growth(3, 0.05, 1, 0.3)[1]
    quote("example", rf"\$\\Rind={num}\$ and \$\\Rgr={num}\$", r_ind(3, 0.05, 1, 0.3), big)
    quote("formula values", rf"against \${num}\$ and \${num}\$ from the formulas", r_ind(3, 0.05, 1, 0.3), big)
    quote("dotted line at p_c", rf"coordinates \{{\({num},0\)", brentq(lambda p: r_ind(3, 0.05, 1, p) - 1, 0.1, 0.99))
    bad = 0
    for name, text, value in checks:
        ok = abs(float(text) - value) <= 0.5 * 10 ** -len(text.split(".")[1]) + 1e-9
        bad += not ok
        print("ok  " if ok else "FAIL", name, text, f"{value:.5f}")
    for file, f in (("printed.dat", lambda p: r_printed(1, 1, 1, p)), ("corrected.dat", lambda p: r_ind(1, 1, 1, p)),
                    ("rind.dat", lambda p: r_ind(3, 0.05, 1, p)), ("rstar.dat", lambda p: r_growth(3, 0.05, 1, p)[1])):
        rows = np.loadtxt(PAPER / "data" / file)
        errors = np.array([abs(f(p) - y) for p, y in rows])
        ok = len(rows) >= 10 and bool(np.isfinite(errors).all()) and errors.max() < 2e-5
        bad += not ok
        print("ok  " if ok else "FAIL", file, len(rows), "points")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
