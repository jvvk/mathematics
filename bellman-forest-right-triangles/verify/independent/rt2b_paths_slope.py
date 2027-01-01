"""RT2 both, sloping path: rebuild from both.md, check with escape.py (both handednesses), length = E."""
import math, sys
import numpy as np
sys.path.insert(0, '..')
from escape import escapes, right_triangle
from flint import arb
from mpmath import mp, mpf
import rt2b_slope as KS
def path(kf):
    q = KS.derived(arb(kf), [arb(mp.nstr(v, 48)) for v in KS.point(mpf(kf))]); f = {n: float(v.mid()) for n, v in q.items() if hasattr(v, 'mid')}
    k = float(kf); x, h, X, H, w, D, a, b, s = (f[n] for n in 'x h X H w D a b s'.split())
    E = np.array([x + w, 0.]); T = np.array([x, h]); Xp = np.array([X, H])
    cen = E + np.array([-D - k*H, H - k*D]); C = lambda v: cen + s*np.array([math.sin(v), math.cos(v)])
    assert np.allclose(C(a) - Xp, f['m']*np.array([math.cos(a), -math.sin(a)]), atol=1e-12)
    assert np.allclose(E - C(b), f['n']*np.array([math.cos(b), -math.sin(b)]), atol=1e-12)
    assert abs(np.linalg.norm(Xp - T) - f['d']) < 1e-12
    M = np.array([-1., 1.])
    right = [("seg", T, Xp), ("seg", Xp, C(a)), ("arc", cen, s, math.pi/2 - a, math.pi/2 - b), ("seg", C(b), E)]
    left = [("seg", E*M, C(b)*M), ("arc", cen*M, s, math.pi/2 + b, math.pi/2 + a), ("seg", C(a)*M, Xp*M), ("seg", Xp*M, T*M)]
    return left + [("seg", T*M, T)] + right, f['L']
for kf in ['0.46822', '0.47', '0.48', '0.49', '0.4964']:
    pth, L = path(kf)
    res = escapes(right_triangle(math.degrees(math.atan(float(kf)))), pth, reflections=True)
    print(f"k={kf} len={res['length']:.12f} formula={L:.12f} margins {res['max_margin']:.2e} {res['mirror_max_margin']:.2e} esc={res.get('escapes')}")
