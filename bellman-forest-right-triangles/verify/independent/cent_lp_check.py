"""Claude: make the float L_m point feasible in 50-digit arithmetic by scaling (all constraints are <= with
nonnegative right sides, origin feasible), giving a rigorous-in-practice lower bound on L_m."""
import sys
import numpy as np
from mpmath import mp, mpf, sqrt as msqrt, atan, cos, sin, pi
from scipy.optimize import linprog
import cent_lp

mp.dps = 50


def check(k: str, m: int, tol: float = 1e-10):
    kf = float(k)
    # rebuild A in floats for the solve, then in mp for the check
    import inspect
    c = 1 / np.sqrt(1 + kf * kf)
    Lf, f = cent_lp.L(kf, m)
    # resolve with tight tolerances to get the point
    src = inspect.getsource(cent_lp.L).replace('method="highs")', 'method="highs", options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))').replace("return -res.fun, 2 * q", "return res.x")
    ns = {}; exec(src, cent_lp.__dict__, ns); xs = ns["L"](kf, m)
    K = mpf(k); C = 1 / msqrt(1 + K * K); S = K * C; Q = S * C; T = atan(K)
    M = (pi / 2 + T) / 2; a, b = cos(M), sin(M)
    W = [mpf(i) / m for i in range(-(m // 8), m // 8 + 1)]
    p, J = mpf(max(xs[0], 0)), mpf(max(xs[1], 0)); nu = [mpf(max(v, 0)) for v in xs[2:]]
    U = sum(nu); V = sum(w * v for w, v in zip(W, nu))
    r = (C * (J + a * U + b * V), p + S * J + C * (b * U - a * V))
    R = (r[0] + (S * p + J) * C, r[1] - (S * p + J) * S)
    F = (Q * p + 2 * C * J + 2 * b * U + 2 * a * V, C * C * p)
    worst = mpf(0)
    for i in range(m + 1):
        z = mpf(i) / m; hz = msqrt(1 + z * z)
        for x, y in (r, R, F):
            worst = max(worst, (x + z * y) / hz, (z * x + y) / hz)
    for z in W:
        lhs = (a - b * z) * R[0] + (b + a * z) * R[1] + sum((max(w - z, 0) + S * max(-w - z, 0)) * v for w, v in zip(W, nu))
        worst = max(worst, lhs / msqrt(1 + z * z))
    B = p + J + sum(msqrt(1 + w * w) * v for w, v in zip(W, nu))
    Llow = B / worst  # scaled point is feasible
    print(f"k={k} m={m} worst ratio {mp.nstr(worst - 1, 3)}  E >= 2q L/(1+1/8m^2) >= {mp.nstr(2 * Q * Llow / (1 + mpf(1) / (8 * m * m)), 14)}  float upper 2qL {mp.nstr(2*Q*mpf(Lf),12)}")


if __name__ == "__main__":
    for k, m in (("0.363156988", 800), ("0.363156988", 3200), ("0.371504085", 3200), ("0.3673", 800)):
        check(k, m)
