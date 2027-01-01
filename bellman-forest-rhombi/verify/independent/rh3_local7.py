"""Cold check (Claude) of RH3 section 7: the local measure with base atoms, 5.9 deg to a0.

Per side (contact t, widening h in [0, H], base search found or not), atoms in the side's own angle coordinate:
  base theta = t - 2a - h with weight s (s = R0 - sigma (h - h0) if found; s = 0 and h = H if not),
  z = t - a - h with A_z, t with A_t (section 5 polygon weights resolving n_x - n_y, w = x),
  u = t + a with m, b with k, computed from R_s = R - s u_theta - s' conj(u_theta').
x, y0 are the link directions of J_{h0}(v); y = y0 + beta (t - v). R0 = -g_t(v, h0) / (d/dt c(t, t, h0))|_v.
Checks over grids of (a, t, t', h, h', found, found'): every prefix/suffix norm <= 1 and total mass >= 2 (claimed
half-length): P(f) on [a-, a0], W(p_W) on [5.9, a-]. Numerical cold check, not a certificate.
"""

from __future__ import annotations

import math
import sys

import numpy as np

from rh1_cold import u
from rh3_cold import P, R, Wf, f_of, geo, hW, pW_of

A_MINUS, A0 = 5.962311646, 6.682353284
# band table: (A range, t - v range deg, H deg, beta, sigma, radius rule); first range from section 7
BANDS = [
    ((6.54, A0), (-0.166, 0.166), 1.1, 0.54, 0.0),
    ((6.4, 6.54), (-0.453, 0.453), 1.1, 0.54, 0.0),
    ((6.3, 6.4), (-0.805, 0.805), 1.30, 0.46, 0.0),
    ((6.2, 6.3), (-0.905, 0.975), 1.51, 0.46, 0.0),
    ((6.1, 6.2), (-0.558, 0.608), 1.58, 0.46, 0.0),
    ((6.0, 6.1), (-0.511, 0.611), 1.62, 0.68, 0.0),
    ((5.96, 6.0), (-0.552, 0.612), 1.62, 0.68, 0.07),
    ((5.9, 5.96), (-0.562, 0.497), 1.62, 0.68, 0.07),
]


def link_dirs(a, t, h0):
    b, T, Q = geo(a, t)
    J = u(t - (a + h0) / 2) / math.cos((a + h0) / 2)
    d1, d2 = J - Q, T - J
    return math.atan2(-d1[0], d1[1]), math.atan2(-d2[0], d2[1])


def T_of(a, t):
    return geo(a, t)[1]


def conj(vv):
    return np.array([vv[0], -vv[1]])


def side_atoms(a, t, x, y, h, s, base_theta, other_s, other_theta):
    b = math.pi / 2 - a / 2
    z = t - a - h
    j = t - z
    Az = (math.cos(t - y) - math.cos(t - x)) / math.sin(j)
    At = (math.cos(z - x) - math.cos(z - y)) / math.sin(j)
    Rv = np.array([2 * math.sin(x) - math.sin(y), math.cos(y)])  # w = x
    Rs = Rv - s * u(base_theta) - other_s * conj(u(other_theta))
    uu = t + a
    det = lambda p_, q_: p_[0] * q_[1] - p_[1] * q_[0]
    m = det(Rs, u(b)) / math.sin(b - uu)
    k = det(u(uu), Rs) / math.sin(b - uu)
    feas = (
        Az > 0
        and At > 0
        and (y - x) >= 2 * j - 1e-15
        and 0 <= m <= 2 * math.sin(uu - y) + 1e-15
        and k >= 0
        and 0 < base_theta < x < z < t < y < uu < b
        and s <= 2 * math.sin(x - base_theta) + 1e-15
    )
    atoms = [(base_theta, s), (z, Az), (t, At), (uu, m), (b, k)]
    return atoms, feas


def max_prefix_suffix(atoms):
    atoms = sorted(atoms)
    vecs = np.array([mm * u(ang) for ang, mm in atoms])
    c = np.cumsum(vecs, axis=0)
    pre = np.linalg.norm(c, axis=1).max()
    suf = np.linalg.norm(np.cumsum(vecs[::-1], axis=0), axis=1).max()
    return max(pre, suf)


def main() -> int:
    bad = 0
    for (lo, hi), (dlo, dhi), Hdeg, beta, sigma in BANDS:
        worst_ratio, worst_norm, infeas = 9.0, 0.0, 0
        for A in np.linspace(lo, hi, 3):
            a = R(A)
            wbranch = A < A_MINUS
            v = pW_of(a) if wbranch else f_of(a)
            h0 = hW(a, v) if wbranch else 0.0
            claim = 2 * (Wf(a, v) if wbranch else P(a, v))
            x, y0 = link_dirs(a, v, h0)

            def g(t, h):  # side mass G_P at w = x, z = t - a - h
                yy = y0 + beta * (t - v)
                z = t - a - h
                J = u((t + z) / 2) / math.cos((t - z) / 2)
                T = T_of(a, t)
                Rv = np.array([2 * math.sin(x) - math.sin(yy), math.cos(yy)])
                nx, ny = (
                    np.array([-math.sin(x), math.cos(x)]),
                    np.array([-math.sin(yy), math.cos(yy)]),
                )
                return T @ Rv + J @ (nx - ny)

            def c(t, t2, h):
                return 1 - (T_of(a, t) + conj(T_of(a, t2))) @ u(t - 2 * a - h)

            eps = 1e-6
            gt = (g(v + eps, h0) - g(v - eps, h0)) / (2 * eps)
            ct = (c(v + eps, v + eps, h0) - c(v - eps, v - eps, h0)) / (2 * eps)
            R0 = -gt / ct
            H = R(Hdeg)
            tgrid = v + np.radians(np.linspace(dlo, dhi, 5))
            hgrid = list(np.linspace(0, H, 5))
            # first range (A >= 6.4): a failed base search (s = 0, h = H) is part of the local measure;
            # extension bands (A < 6.4): the report routes it to row G finite tests (section 8), not here
            cases = [(h, True) for h in hgrid] + ([(H, False)] if lo >= 6.4 else [])
            for t1 in tgrid:
                for t2 in tgrid:
                    for h1, f1 in cases:
                        for h2, f2 in cases:
                            y1, y2 = y0 + beta * (t1 - v), y0 + beta * (t2 - v)
                            s1 = (R0 - sigma * (h1 - h0)) if f1 else 0.0
                            s2 = (R0 - sigma * (h2 - h0)) if f2 else 0.0
                            th1, th2 = t1 - 2 * a - h1, t2 - 2 * a - h2
                            at1, ok1 = side_atoms(a, t1, x, y1, h1, s1, th1, s2, th2)
                            at2, ok2 = side_atoms(a, t2, x, y2, h2, s2, th2, s1, th1)
                            if not (ok1 and ok2):
                                infeas += 1
                                continue
                            atoms = at1 + [(-ang, mm) for ang, mm in at2]
                            nrm = max_prefix_suffix(atoms)
                            mass = sum(mm for _, mm in atoms)
                            worst_norm = max(worst_norm, nrm)
                            worst_ratio = min(worst_ratio, mass / claim)
        ok = worst_ratio >= 1 - 1e-9 and worst_norm <= 1 + 1e-9 and infeas == 0
        bad += not ok
        print(
            f"A {lo}-{hi:.4f}: min mass/claim {worst_ratio:.9f}, max prefix/suffix norm {worst_norm:.9f}, "
            f"infeasible configurations {infeas}  {'OK' if ok else 'FAIL'}"
        )
    print("RESULT:", "ALL OK" if bad == 0 else f"{bad} FAIL")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
