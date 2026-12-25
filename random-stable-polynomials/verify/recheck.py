"""Independent numerical check, sharing no code with experiment.py, certify.cpp or ratio.cpp.

Stability is decided from eigenvalues of batched companion matrices (numpy.linalg.eigvals), not from a
Schur-Cohn reduction. Checks:
  1. nu_N: fraction of uniform-simplex coefficient vectors that are Hurwitz stable, against the exact
     values N! prod_{k<=N} 2^-k B(1/2, floor((k-1)/2)+1) implied by the bijection (LEDGER L6).
  2. p_n for Gaussian coefficients, n <= 6, against p1 = 1/2, p2 = 1/4, p3 = 1/16 and the integral formula
     p_n = c_n V_n E||B||^{-n-1} evaluated with B uniform on H_n (obtained here by rejection from the simplex).
  3. q_n (unit disc) for n <= 8: q_1 against 1/2, and q_2..q_8 each inside the certified interval of
     Proposition 6.3 widened by four standard errors of the sample; the hard-coded intervals are checked
     against the certificate output finalbounds.txt, and their chain gives q_1 > ... > q_8.
  The integral formula is compared with p_2 = 1/4, p_3 = 1/16 and with direct sampling of p_4.
Every comparison allows four standard errors and prints FAIL otherwise.
Run:  python3 -I recheck.py   (about a minute; fixed seed)
"""

from __future__ import annotations

import math
import sys

import numpy as np

RNG = np.random.default_rng(1225)
CHUNK = 200_000


def roots_batch(coef: np.ndarray) -> np.ndarray:
    """coef: (M, n+1) ascending coefficients with nonzero leading term; returns (M, n) roots."""
    m, k = coef.shape
    n = k - 1
    comp = np.zeros((m, n, n))
    comp[:, 1:, :-1] = np.eye(n - 1)
    comp[:, :, -1] = -coef[:, :-1] / coef[:, -1:]
    return np.linalg.eigvals(comp)


def hurwitz(coef: np.ndarray) -> np.ndarray:
    return (roots_batch(coef).real < 0).all(axis=1)


def schur(coef: np.ndarray) -> np.ndarray:
    return (np.abs(roots_batch(coef)) < 1).all(axis=1)


def nu_exact(n: int) -> float:
    v = 1.0
    for k in range(1, n + 1):
        h = (k - 1) // 2
        beta = math.exp(math.lgamma(0.5) + math.lgamma(h + 1) - math.lgamma(h + 1.5))
        v *= 2.0 ** (-k) * beta
    return math.factorial(n) * v


def c(n: int) -> float:
    return math.exp(math.lgamma((n + 1) / 2) - (n + 1) / 2 * math.log(math.pi))


# Certified enclosures of q_n (Proposition 6.3; certify.cpp output finalbounds.txt), copied from the paper.
Q_BOUNDS = {
    2: (0.301734357, 0.306430550),
    3: (0.168319866, 0.176698393),
    4: (0.096192221, 0.109674387),
    5: (0.052391099, 0.066401953),
    6: (0.031455415, 0.038868165),
    7: (0.017223232, 0.023640111),
    8: (0.009354728, 0.015090078),
}


P_INT: dict[int, tuple[float, float]] = {}


def check_bounds_file() -> bool:
    """The hard-coded enclosures must equal the certificate output."""
    rows = {}
    for line in open("finalbounds.txt"):
        k, lo, hi = line.split()
        rows[int(k)] = (float(lo), float(hi))
    return rows == Q_BOUNDS


def main() -> int:
    bad = 0
    same = check_bounds_file()
    print(f"0. enclosures equal finalbounds.txt: {'ok' if same else 'FAIL'}")
    bad += not same
    print("1. uniform-simplex Hurwitz fraction nu_N (exact from the bijection)")
    for n in range(2, 8):
        total, hits, inv = 0, 0, []
        need = 2_000_000 if n >= 6 else 1_000_000
        while total < need:
            x = RNG.dirichlet(np.ones(n + 1), CHUNK)
            ok = hurwitz(x)
            hits += int(ok.sum())
            inv.append(np.linalg.norm(x[ok], axis=1) ** (-(n + 1)))
            total += CHUNK
        est, exact = hits / total, nu_exact(n)
        se = math.sqrt(max(exact * (1 - exact), 0.0) / total)
        z = (est - exact) / se if se > 1e-12 else (0.0 if abs(est - exact) < 1e-9 else 99.0)
        flag = "ok" if abs(z) < 4 else "FAIL"
        bad += flag == "FAIL"
        # p_n from the integral formula: V_n = nu_n / n!, E over uniform H_n by rejection
        w = np.concatenate(inv)
        p_int = c(n) * exact / math.factorial(n) * w.mean()
        p_int_se = c(n) * exact / math.factorial(n) * w.std() / math.sqrt(len(w))
        P_INT[n] = (p_int, p_int_se)
        print(
            f"  N={n}: est {est:.6f}  exact {exact:.6f}  z={z:+.2f} {flag}   p_n(integral) {p_int:.6g}"
        )
    chain = [0.5] + [Q_BOUNDS[n] for n in range(2, 9)]
    ok_chain = all((chain[i] if i == 0 else chain[i][0]) > chain[i + 1][1] for i in range(len(chain) - 1))
    print(f"0. certified chain q_1 > ... > q_8 from the enclosures: {'ok' if ok_chain else 'FAIL'}")
    bad += not ok_chain
    print("2. Gaussian p_n and 3. unit-disc q_n, direct sampling")
    known = {1: 0.5, 2: 0.25, 3: 1 / 16}
    q_prev = None
    for n in range(1, 9):
        total, hp, hq = 0, 0, 0
        while total < 2_000_000:
            g = RNG.standard_normal((CHUNK, n + 1))
            if n >= 2:
                hp += int(hurwitz(g).sum())
                hq += int(schur(g).sum())
            else:
                hp += int(((g[:, 0] / g[:, 1]) > 0).sum())
                hq += int((np.abs(g[:, 0] / g[:, 1]) < 1).sum())
            total += CHUNK
        p, q = hp / total, hq / total
        line = f"  n={n}: p_n {p:.6g} ({hp} hits)  q_n {q:.6f}"
        if n == 1:
            sq1 = math.sqrt(0.25 / total)
            ok1 = abs(q - 0.5) < 4 * sq1
            line += f"  q_1 vs 1/2 {'ok' if ok1 else 'FAIL'}"
            bad += not ok1
        if n in P_INT:
            pi_, pse = P_INT[n]
            ref, rse = (known[n], 0.0) if n in known else (p, math.sqrt(p * (1 - p) / total))
            zi = (pi_ - ref) / math.hypot(pse, rse)
            okI = abs(zi) < 4
            line += f"  integral {pi_:.6g} z={zi:+.2f}{'' if okI else ' FAIL'}"
            bad += not okI
        if n in known:
            se = math.sqrt(known[n] * (1 - known[n]) / total)
            zz = (p - known[n]) / se
            line += f"  vs {known[n]:.6g} z={zz:+.2f}"
            if abs(zz) >= 4:
                line += " FAIL"
                bad += 1
        if n in Q_BOUNDS:
            lo, hi = Q_BOUNDS[n]
            sq = 4 * math.sqrt(q * (1 - q) / total)
            inside = lo - sq <= q <= hi + sq
            line += f"  in [{lo:.4f},{hi:.4f}]" if inside else f"  outside [{lo:.4f},{hi:.4f}] FAIL"
            bad += not inside
        if q_prev:
            line += f"  q_n/q_(n-1) {q / q_prev:.4f}"
        q_prev = q
        print(line)
    print("PASS" if bad == 0 else f"FAILED ({bad})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
