"""Claude: own float solve of central.md's L_m (cross-check of the central formula against the overlap values at the
joins; not part of any proof). Built from the displayed formulas only: r, R, F, the direction cuts and rows (1)."""
import sys
import numpy as np
from scipy.optimize import linprog


def L(k: float, m: int) -> float:
    c = 1 / np.sqrt(1 + k * k); s = k * c; q = s * c; t = np.arctan(k)
    M = (np.pi / 2 + t) / 2; a, b = np.cos(M), np.sin(M)
    W = np.arange(-(m // 8), m // 8 + 1) / m
    nv = 2 + len(W)  # p, J, nu_w
    def lin(cp, cJ, cU, cV):  # coefficient row: cp p + cJ J + cU U + cV V
        row = np.zeros(nv); row[0] = cp; row[1] = cJ; row[2:] = cU + cV * W; return row
    rx, ry = lin(0, c, c * a, c * b), lin(1, s, c * b, -c * a)
    Rx, Ry = rx + lin(s * c, c, 0, 0), ry + lin(-s * s, -s, 0, 0)
    Fx, Fy = lin(q, 2 * c, 2 * b, 2 * a), lin(c * c, 0, 0, 0)
    A, ub = [], []
    for z in np.arange(0, m + 1) / m:
        for x, y in ((rx, ry), (Rx, Ry), (Fx, Fy)):
            A += [x + z * y, z * x + y]; ub += [np.hypot(1, z)] * 2
    for z in W:
        row = (a - b * z) * Rx + (b + a * z) * Ry
        row[2:] += np.maximum(W - z, 0) + s * np.maximum(-W - z, 0)
        A.append(row); ub.append(np.hypot(1, z))
    obj = lin(1, 1, 0, 0); obj[2:] = np.sqrt(1 + W * W)
    res = linprog(-obj, A_ub=np.array(A), b_ub=np.array(ub), bounds=(0, None), method="highs")
    assert res.status == 0, res.message
    return -res.fun, 2 * q


if __name__ == "__main__":
    for k, m in ((.3673, 800), (.363156988, 800), (.371504085, 800), (.363156988, 3200), (.371504085, 3200)):
        Lm, f = L(k, m)
        print(f"k={k} m={m}  E in [{f * Lm / (1 + 1 / (8 * m * m)):.10f}, {f * Lm:.10f}]")
