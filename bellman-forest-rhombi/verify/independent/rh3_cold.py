"""Cold check (Claude, independent of route-r3-RH3 code) of RH3 values, switches and paths on [5.9, 8.05] deg.

Normalised units (lengths / sin a). Branches: W(p_W) on [5.9, a-], P(f) on [a-, a0], P(p) on [a0, a1], F* on [a1, 8.05].
Checks: own root solves; switch points a-, a0, a1 inside the report's brackets; quoted values; the polygon, W and arc
paths escape with length = claimed value; continuity with RH2 at 8.05. Numerical cold check, not a certificate.
"""

from __future__ import annotations

import math
import sys

import numpy as np
from rh1_cold import escape_margin, mirror, u
from rh2_cold import funcs as arc_funcs
from rh2_cold import path as arc_path_rh2
from scipy.optimize import brentq, fsolve

R, DEG = math.radians, math.degrees


def n_(t):
    return np.array([-math.sin(t), math.cos(t)])


def geo(a, t):
    b = math.pi / 2 - a / 2
    q = math.tan((b - t - a) / 2)
    T = u(b) - q * n_(b)
    assert np.allclose(T, u(t + a) + q * n_(t + a), atol=1e-12)
    return b, T, np.array([2 * T[0], 0.0])


def P(a, t):
    b, T, Q = geo(a, t)
    J = u(t - a / 2) / math.cos(a / 2)
    return np.linalg.norm(J - Q) + np.linalg.norm(T - J)


def Bf(a, t):
    b, T, Q = geo(a, t)
    return 2 * T[0] * math.cos(t - 2 * a) - 1


def hW(a, t):
    b, T, Q = geo(a, t)
    return t - 2 * a - math.acos(1 / (2 * T[0]))


def Wf(a, t):
    b, T, Q = geo(a, t)
    h = hW(a, t)
    J = u(t - (a + h) / 2) / math.cos((a + h) / 2)
    return np.linalg.norm(J - Q) + np.linalg.norm(T - J)


def deriv(f, a, t, eps=1e-7):
    return (f(a, t + eps) - f(a, t - eps)) / (2 * eps)


def root_near(g, a, c_deg, rad_deg):
    lo, hi = R(c_deg - rad_deg), R(c_deg + rad_deg)
    return brentq(lambda t: g(a, t), lo, hi, xtol=1e-15)


def p_of(a):
    Z = DEG(a) - 8
    c = 28.7191053 - 1.02378252 * Z + 0.03216515 * Z**2 - 0.00176386 * Z**3
    return root_near(lambda a, t: deriv(P, a, t), a, c, 0.01)


def f_of(a):
    return root_near(Bf, a, 30.13966 - 0.14 * (DEG(a) - 6.6), 0.019)


def pW_of(a):
    return root_near(
        lambda a, t: deriv(Wf, a, t), a, 30.219296 - 0.647 * (DEG(a) - 5.96), 0.01
    )


def arc_root(a):
    Z = DEG(a) - 8
    pred = [
        R(28.613298 - 0.921309 * Z + 0.09855 * Z**2),
        R(6.46159 + 0.670466 * Z - 0.0147 * Z**2),
        R(19.014432 + 0.360918 * Z - 0.04535 * Z**2),
    ]
    sol = fsolve(lambda z: arc_funcs(a, *z)["G"], pred, xtol=1e-15)
    assert max(abs(g) for g in arc_funcs(a, *sol)["G"]) < 1e-12
    assert max(abs(DEG(s - p)) for s, p in zip(sol, pred)) < 0.01
    return sol


def Fstar(a):
    return arc_funcs(a, *arc_root(a))["F"]


def poly_path(a, t, widen=False):
    b, T, Q = geo(a, t)
    if widen:
        h = hW(a, t)
        J = u(t - (a + h) / 2) / math.cos((a + h) / 2)
    else:
        J = u(t - a / 2) / math.cos(a / 2)
    sh = np.array([T[0], 0.0])
    pts = [Q - sh, J - sh, T - sh, mirror(J - sh), mirror(Q - sh)]
    length = 2 * (np.linalg.norm(J - Q) + np.linalg.norm(T - J))
    return pts, length


def main() -> int:
    bad = 0
    am = brentq(lambda a: deriv(Wf, a, f_of(a)), R(5.95), R(5.97), xtol=1e-14)
    a0 = brentq(lambda a: Bf(a, p_of(a)), R(6.68), R(6.683), xtol=1e-14)
    a1 = brentq(lambda a: P(a, p_of(a)) - Fstar(a), R(8.02), R(8.03), xtol=1e-14)
    for name, val, lo, hi in (
        ("a-", am, 5.96231165, 5.96231166),
        ("a0", a0, 6.68235328, 6.68235329),
        ("a1", a1, 8.02600023, 8.02600024),
    ):
        ok = lo - 2e-8 < DEG(val) < hi + 2e-8
        bad += not ok
        print(f"{name} = {DEG(val):.9f}  report ({lo}, {hi})  {'OK' if ok else 'FAIL'}")
    # quoted values
    checks = []
    a = R(6.4)
    checks.append(("2P(f) at 6.4", 2 * P(a, f_of(a)), 2.23174464168916, 1e-11))
    a = R(5.9)
    pw = pW_of(a)
    checks += [
        ("p_W at 5.9 (deg)", DEG(pw), 30.25811030495, 1e-8),
        ("h(p_W) at 5.9 (deg)", DEG(hW(a, pw)), 0.1523136068974, 3e-8),  # float derivative limits p_W to ~3e-9 deg; 40-digit mpmath recheck matches to 1e-13
        ("2W(p_W) at 5.9", 2 * Wf(a, pw), 2.235228716798, 1e-10),
    ]
    for A, val in (
        (8.05, 2.2209673874),
        (8.028, 2.2211149213),
        (8.025, 2.2211350311),
        (7.0, 2.2278763185),
        (6.68, 2.2299224877),
    ):
        a = R(A)
        checks.append(
            (f"stationary polygon 2P(p) at {A}", 2 * P(a, p_of(a)), val, 2e-10)
        )
    for A, val in ((6.4, 2.2317446417), (6.0, 2.2345085918)):
        a = R(A)
        checks.append((f"2P(f) at {A}", 2 * P(a, f_of(a)), val, 2e-10))
    for A, val in ((8.05, 2.2209638468), (8.028, 2.2211146240), (8.025, 2.2211351799)):
        a = R(A)
        checks.append((f"arc 2F* at {A}", 2 * Fstar(a), val, 2e-10))
    for name, got, want, tol in checks:
        ok = abs(got - want) < tol
        bad += not ok
        print(f"  {name}: {got:.13f} vs {want}  {'OK' if ok else 'FAIL'}")
    # ordering claims at the switches
    a = R(8.0)
    print(
        f"  at 8.0: P(p) - F* = {P(a, p_of(a)) - Fstar(a):+.2e} (polygon wins below a1: expect < 0)"
    )
    bad += not (P(a, p_of(a)) < Fstar(a))
    a = R(5.93)
    print(
        f"  at 5.93: W(p_W) - P(f) = {Wf(a, pW_of(a)) - P(a, f_of(a)):+.2e} (expect < 0), h(p_W) = {DEG(hW(a, pW_of(a))):.4f} deg (expect > 0)"
    )
    bad += not (Wf(a, pW_of(a)) < P(a, f_of(a)) and hW(a, pW_of(a)) > 0)
    a = R(6.6)
    print(
        f"  at 6.6: B(p) = {Bf(a, p_of(a)):+.2e} (stationary polygon infeasible below a0: expect < 0)"
    )
    bad += not (Bf(a, p_of(a)) < 0)
    # paths
    worst_e, worst_l = 9.0, 0.0
    for A in np.linspace(5.9, 8.05, 44):
        a = R(A)
        if a <= am:
            t = pW_of(a)
            pts, L = poly_path(a, t, widen=True)
            claim = 2 * Wf(a, t)
            arcs = []
        elif a <= a0:
            t = f_of(a)
            pts, L = poly_path(a, t)
            claim = 2 * P(a, t)
            arcs = []
        elif a <= a1:
            t = p_of(a)
            pts, L = poly_path(a, t)
            claim = 2 * P(a, t)
            arcs = []
        else:
            continue
        worst_e = min(worst_e, escape_margin(pts, arcs, a) - 1)
        worst_l = max(worst_l, abs(L - claim))
    for A in (8.027, 8.035, 8.045):
        a = R(A)
        import rh2_cold

        rh2_cold.root = arc_root  # use RH3's predictor for the same equations
        pts, arcs, L, F = arc_path_rh2(a)
        worst_e = min(worst_e, escape_margin(pts, arcs, a) - 1)
        worst_l = max(worst_l, abs(L - 2 * F))
    print(
        f"paths: worst escape margin {worst_e:+.1e}, worst |length - claim| {worst_l:.1e}"
    )
    bad += worst_e < -1e-9 or worst_l > 1e-9
    print("RESULT:", "ALL OK" if bad == 0 else f"{bad} FAIL")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
