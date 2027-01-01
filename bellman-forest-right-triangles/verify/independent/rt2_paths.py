import math, sys
import numpy as np
sys.path.insert(0, '..')
from escape import escapes, right_triangle
from flint import arb
import rt2_direct as m
def path(k):
    h = m.hroot(k); F, L, P = m.sys1(arb(repr(k)), arb(repr(h)))
    a, b, w, z, X, y = (float(P[n].mid()) for n in 'a b w z X y'.split())
    r = 1/k; R = r + k; d = b - 2*w; j = math.tan(w/2)
    f = (k - math.sin(d) - j*math.cos(d))/(R*math.cos(b))
    A, B, D, E = map(np.array, ([0, 0], [y, -z], [X - y, 0], [X, -z]))
    eb = np.array([math.cos(b), -math.sin(b)]); Fp = f*eb
    cen = np.array([k/R, (X - k*z)/R]); rad = 1/R
    C = lambda v: cen + rad*np.array([-math.sin(v), -math.cos(v)])
    piece = [("seg", A, Fp), ("seg", Fp, C(d)), ("arc", cen, rad, -math.pi/2 - d, -math.pi/2 - a), ("seg", C(a), B)]
    def half(pc):
        if pc[0] == "seg": return ("seg", E - pc[2], E - pc[1])
        return ("arc", E - pc[1], pc[2], pc[4] + math.pi, pc[3] + math.pi)
    pth = piece + [("seg", B, D)] + [half(pc) for pc in reversed(piece)]
    return pth, float(L.mid()), w
for k in [0.5774, 0.59, 0.62, 0.65, 0.67, 0.6708, 0.68, 0.69, 0.7]:
    pth, L, w = path(k)
    res = escapes(right_triangle(math.degrees(math.atan(k))), pth, reflections=True)
    # escape.py's triangle is the mirror of the paper's: 'mirror' = paper direct
    print(f"k={k} w={w:.5f} len={res['length']:.12f} formula={L:.12f} paper-direct margin={res['mirror_max_margin']:.2e} (other hand {res['max_margin']:.2e})")
