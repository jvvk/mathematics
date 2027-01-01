"""RT2 both: rebuild the symmetric path from both.md and test escape with Claude's LP-free checker (escape.py)."""
import math, sys
import numpy as np
sys.path.insert(0, '..')
from escape import escapes, right_triangle
import mpmath as mp
from rt2b_cons import solve, quantities
def path(k):
    h = solve(k); q = {n: float(v) for n, v in quantities(mp.mpf(k), h).items()}; h = float(h)
    x, w, D, a, b, s = q['x'], q['w'], q['D'], q['a'], q['b'], q['s']
    E = np.array([x + w, 0.]); T = np.array([x, h])
    cen = E + np.array([-D - k*h, h - k*D]); C = lambda v: cen + s*np.array([math.sin(v), math.cos(v)])
    assert np.allclose(C(a) - T, q['m']*np.array([math.cos(a), -math.sin(a)]), atol=1e-12)
    assert np.allclose(E - C(b), q['n']*np.array([math.cos(b), -math.sin(b)]), atol=1e-12)
    right = [("seg", T, C(a)), ("arc", cen, s, math.pi/2 - a, math.pi/2 - b), ("seg", C(b), E)]
    M = np.array([-1., 1.])
    left = [("seg", E*M, C(b)*M), ("arc", cen*M, s, math.pi/2 + b, math.pi/2 + a), ("seg", C(a)*M, T*M)]
    return left + [("seg", T*M, T)] + right, q['L']
if __name__ == '__main__':
    for k in [0.497, 0.51, 0.53, 0.55, 0.57735, 0.6, 0.62, 0.627]:
        pth, L = path(k)
        res = escapes(right_triangle(math.degrees(math.atan(k))), pth, reflections=True)
        print(f"k={k} len={res['length']:.12f} formula={L:.12f} margins {res['max_margin']:.2e} {res['mirror_max_margin']:.2e} esc={res.get('escapes')}")
