"""Rebuild RT1 straight and circular paths from the printed formulas; test escape with escape.py (Claude's LP checker)."""
import math, sys
import numpy as np
sys.path.insert(0, '..'); sys.path.insert(0, '.')
from escape import escapes, right_triangle, length
sys.path.insert(0, 'paperA')
from rt1_circ import params, caseA
from mpmath import mpf
def straight(k):
    r = 1/k; l = r/3; y = 1/(3*(1+l*l)); z = l*y; X = 3*y
    A, B, D, E = map(np.array, ([0, 0], [y, -z], [X-y, 0], [X, -z]))
    return [("seg", A, B), ("seg", B, D), ("seg", D, E)], 1/math.sqrt(1+l*l)
def circular(k):
    P = params(mpf(k)); a, b, h = float(P['a']), float(P['b']), float(P['h'])
    r = 1/k; R = r + k
    z = (1 + (k*math.sin(b) - 1)/math.cos(b))/R; X = 1 - r*z; y = (k - h)/R
    A, B, D, E = map(np.array, ([0, 0], [y, -z], [X-y, 0], [X, -z]))
    cen = np.array([k/R, (X - k*z)/R]); rad = 1/R
    Cu = lambda u: cen + rad*np.array([-math.sin(u), -math.cos(u)])
    piece = [("seg", A, Cu(b)), ("arc", cen, rad, -math.pi/2 - b, -math.pi/2 - a), ("seg", Cu(a), B)]
    def half(pc):  # x -> E - x, reversed traversal
        if pc[0] == "seg": return ("seg", E - pc[2], E - pc[1])
        return ("arc", E - pc[1], pc[2], pc[4] + math.pi, pc[3] + math.pi)
    path = piece + [("seg", B, D)] + [half(pc) for pc in reversed(piece)]
    Lf = float(caseA(P, N=4)['L'])
    return path, Lf
for k in [0.70, 0.72, 0.75, 0.78, 0.784, 0.786, 0.80, 0.90, 1.0]:
    kstar = 0.78497785869
    path, Lf = circular(k) if k < kstar else straight(k)
    F = right_triangle(math.degrees(math.atan(k)))
    res = escapes(F, path, reflections=True)
    print(f"k={k} {'circ' if k < kstar else 'str '} len={res['length']:.12f} formula={Lf:.12f} "
          f"direct_margin={res['max_margin']:.2e} escapes={res['max_margin'] <= 1e-9} mirror_margin={res['mirror_max_margin']:.2e}")
