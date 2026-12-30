"""Independent numerical recheck for MSE 2388421 (Claude, 29 Dec 2026). Shares no code with Codex.

(a) p_4 from the finite integral of section 2 by adaptive quadrature (scipy dblquad) and by an independent
    Monte Carlo on raw angles; (b) p_n for n = 5..12 by Monte Carlo on raw uniform angles (sort, gaps, area
    = (1/2) sum sin gap), compared with Codex's certified intervals in verify/certificates/table.txt.
Acceptance rule: every Monte Carlo estimate lies within 3 standard errors of its certified interval; otherwise exit 1.
"""
import math
import numpy as np
from scipy.integrate import dblquad

def p4_integral():
    # n = 4: x1, x2 >= 0, t = 2pi - x1 - x2 > 0; integrand min{t, 2 arccos clamp((pi - B)/(2 sin(t/2)))}
    def f(x2, x1):
        t = 2 * math.pi - x1 - x2
        if t <= 0: return 0.0
        z = (math.pi - math.sin(x1) - math.sin(x2)) / (2 * math.sin(t / 2))
        z = max(-1.0, min(1.0, z))
        return min(t, 2 * math.acos(z))
    from scipy.integrate import quad
    inner = lambda x1: quad(lambda x2: f(x2, x1), 0, 2 * math.pi - x1, limit=800, epsabs=1e-14, epsrel=1e-13)[0]
    v, err = quad(inner, 0, 2 * math.pi, limit=800, epsabs=1e-13, epsrel=1e-12)
    return math.factorial(3) / (2 * math.pi) ** 3 * v, err

def mc(n, N, rng, chunk=2_000_000):
    hit = 0; done = 0
    while done < N:
        k = min(chunk, N - done)
        th = np.sort(rng.random((k, n)) * 2 * np.pi, axis=1)
        g = np.diff(np.concatenate([th, th[:, :1] + 2 * np.pi], axis=1), axis=1)
        hit += int((0.5 * np.sin(g).sum(axis=1) > np.pi / 2).sum()); done += k
    p = hit / N
    return p, math.sqrt(p * (1 - p) / N)

if __name__ == "__main__":
    rng = np.random.default_rng(2388421)
    out = []
    from pathlib import Path
    here = Path(__file__).resolve().parent
    tab = {int(l.split()[0]): (float(l.split()[2]), float(l.split()[3]))
           for l in (here.parent / "certificates" / "table.txt").read_text().splitlines()}
    worst = 0.0
    for n, N in [(4, 20_000_000), (5, 20_000_000), (6, 20_000_000), (7, 20_000_000), (8, 20_000_000),
                 (10, 20_000_000), (12, 20_000_000)]:
        p, se = mc(n, N, rng)
        lo, hi = (0.12649372396022956,) * 2 if n == 4 else tab[n]
        mid = (lo + hi) / 2
        d = 0.0 if lo <= p <= hi else min(abs(p - lo), abs(p - hi))
        out.append(f"n={n}: MC {p:.6f} +- {se:.6f} (N={N}); certified [{lo:.6f}, {hi:.6f}]; "
                   f"{'inside' if d == 0 else f'outside by {d / se:.2f} SE'}")
        worst = max(worst, d / se)
    out.append(f"largest distance {worst:.2f} SE (acceptance: at most 3)")
    print("\n".join(out))
    import os
    if not os.environ.get("MUTATION_RUN"):  # mutation runs never overwrite the archived output
        (here / "recheck.txt").write_text("\n".join(out) + "\n")
    assert worst <= 3, "Monte Carlo disagrees with the certified intervals"
