"""Independent numerical check, sharing no code with experiment.py, certify.cpp or ratio.cpp.

Stability is decided from eigenvalues of batched companion matrices (numpy.linalg.eigvals), not from a
Schur-Cohn reduction. Checks:
  0. The hard-coded enclosures of Proposition 6.3 equal the certificate output finalbounds.txt, the
     five-decimal enclosures printed in the paper contain them, and their chain gives q_1 > ... > q_8.
  1. nu_N for N = 2..7: fraction of uniform-simplex coefficient vectors that are Hurwitz stable, against the
     exact values of Proposition 1.1. The same samples give p_N by the integral formula of Lemma 3.1,
     p_N = c_N V_N E||B||^{-N-1} with B uniform on H_N (by rejection from the simplex).
  2. p_n for Gaussian coefficients, n = 1..8, by direct sampling: against p_1 = 1/2, p_2 = 1/4, p_3 = 1/16,
     and the integral values of step 1 against p_2, p_3 (exact) and p_4..p_7 (direct). The direct
     comparison uses exact binomial tails of the hit count, so it stays valid for rare events.
  3. q_n (unit disc), n = 1..8, by direct sampling: q_1 against 1/2, and q_2..q_8 inside the certified
     enclosures widened by four standard errors.
  4. The disc integral of Lemma 3.1 with the Jacobian of Lemma 2.5: q_n = c_n vol(S_n) E||P||^{-n-1}, P
     uniform on S_n (reflection coefficients with beta laws), against direct q_n, n = 2..8.
Each comparison allows four standard errors (or a binomial tail below 3e-5) and prints FAIL otherwise.
Run:  python3 -I recheck.py   (about three minutes; fixed seed)
"""

from __future__ import annotations

import math
import sys

import numpy as np

RNG = np.random.default_rng(1225)
RNG_DISC = np.random.default_rng(2512)  # separate stream: step 4 leaves the direct samples unchanged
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


# Certified enclosures of q_n (Proposition 6.3), copied from the certificate output finalbounds.txt;
# the paper prints them rounded outwards to five decimals (PAPER_BOUNDS, checked to contain these).
Q_BOUNDS = {
    2: (0.301734357, 0.306430550),
    3: (0.168319866, 0.176698393),
    4: (0.096192221, 0.109674387),
    5: (0.052391099, 0.066401953),
    6: (0.031455415, 0.038868165),
    7: (0.017223232, 0.023640111),
    8: (0.009354728, 0.015090078),
}


PAPER_BOUNDS = {
    2: (0.30173, 0.30644),
    3: (0.16831, 0.17670),
    4: (0.09619, 0.10968),
    5: (0.05239, 0.06641),
    6: (0.03145, 0.03887),
    7: (0.01722, 0.02365),
    8: (0.00935, 0.01510),
}


P_INT: dict[int, tuple[float, float]] = {}


def binomial_tails(k: int, total: int, p: float) -> tuple[float, float]:
    """P(X <= k) and P(X >= k) for X ~ Binomial(total, p), by summing the pmf in log space."""
    if p <= 0:
        return 1.0, (1.0 if k == 0 else 0.0)
    if p >= 1:
        return (1.0 if k >= total else 0.0), 1.0
    lt = math.lgamma(total + 1)
    logpmf = [lt - math.lgamma(i + 1) - math.lgamma(total - i + 1) + i * math.log(p) + (total - i) * math.log1p(-p)
              for i in range(k + 1)]
    m = max(logpmf)
    le = math.exp(m) * sum(math.exp(x - m) for x in logpmf)
    ge = 1.0 - le + math.exp(logpmf[-1])
    return min(le, 1.0), min(max(ge, 0.0), 1.0)


def rare_ok(hits: int, total: int, p_int: float, p_se: float) -> bool:
    """Direct hit count consistent with every mean in total * [p_int - 4 p_se, p_int + 4 p_se]: the upper tail at the
    lowest mean and the lower tail at the highest mean both exceed 3e-5. This is stricter than consistency with some
    mean in the interval. The tails are exact binomial tails of the count of hits among `total` samples."""
    lo, hi = max(p_int - 4 * p_se, 0.0), p_int + 4 * p_se
    return binomial_tails(hits, total, lo)[1] > 3e-5 and binomial_tails(hits, total, min(hi, 1.0))[0] > 3e-5


def disc_integral(n: int, samples: int) -> tuple[float, float]:
    """q_n = c_n vol(S_n) E||P||^{-n-1}, P uniform on S_n built from reflection coefficients."""
    vol = 1.0
    P = np.ones((samples, 1))
    for j in range(1, n + 1):
        a, b = j // 2, (j - 1) // 2
        vol *= 2.0**j * math.gamma(a + 1) * math.gamma(b + 1) / math.gamma(a + b + 2)
        t = 2 * RNG_DISC.beta(a + 1, b + 1, samples) - 1
        zP = np.concatenate([np.zeros((samples, 1)), P], axis=1)  # ascending, degree j
        P = zP + t[:, None] * zP[:, ::-1]
    w = np.linalg.norm(P, axis=1) ** (-(n + 1))
    k = c(n) * vol
    return k * w.mean(), k * w.std() / math.sqrt(samples)


def check_bounds_file() -> bool:
    """The hard-coded enclosures must equal the certificate output and lie inside the paper's printed ones."""
    rows = {}
    for line in open("finalbounds.txt"):
        k, lo, hi = line.split()
        rows[int(k)] = (float(lo), float(hi))
    inside = all(PAPER_BOUNDS[k][0] <= lo and hi <= PAPER_BOUNDS[k][1] for k, (lo, hi) in Q_BOUNDS.items())
    return rows == Q_BOUNDS and inside


def main() -> int:
    bad = 0
    same = check_bounds_file()
    print(f"0. enclosures equal finalbounds.txt and lie inside the paper's: {'ok' if same else 'FAIL'}")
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
    print("2. Gaussian p_n, 3. unit-disc q_n (direct sampling) and 4. disc integral")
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
            if n in known:
                zi = (pi_ - known[n]) / pse
                okI = abs(zi) < 4
                line += f"  integral {pi_:.6g} z={zi:+.2f}{'' if okI else ' FAIL'}"
            else:
                okI = rare_ok(hp, total, pi_, pse)
                line += f"  integral {pi_:.6g} (expected {total * pi_:.1f} hits){'' if okI else ' FAIL'}"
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
            line += f"  in [{lo:.4f},{hi:.4f}] (4 se)" if inside else f"  outside [{lo:.4f},{hi:.4f}] FAIL"
            bad += not inside
            qi, qse = disc_integral(n, 400_000)
            zq = (qi - q) / math.hypot(qse, math.sqrt(q * (1 - q) / total))
            okq = abs(zq) < 4
            line += f"  disc integral {qi:.6f} z={zq:+.2f}{'' if okq else ' FAIL'}"
            bad += not okq
        if q_prev:
            line += f"  q_n/q_(n-1) {q / q_prev:.4f}"
        q_prev = q
        print(line)
    print("PASS" if bad == 0 else f"FAILED ({bad})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
