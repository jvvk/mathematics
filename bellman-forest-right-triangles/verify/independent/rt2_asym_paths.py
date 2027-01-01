import math, sys
import numpy as np
sys.path.insert(0, '..')
from escape import escapes, right_triangle
import rt2_asym as AS
from flint import arb
for kf in [0.5203, 0.53, 0.54, 0.55, 0.556, 0.56, 0.564]:
    z = [float(v) for v in AS.point_solve(kf)]
    G, l, A, B, p, h, D, m, n, y = z
    k = kf; t = math.atan(k); s, c = math.sin(t), math.cos(t)
    g, L, a, b = (math.sqrt(1 - v*v) for v in (G, l, A, B))
    alp, bet = math.atan2(a, A), math.atan2(b, B)
    x = h*G/g
    O = np.array([0., 0.]); V = np.array([x, h]); T = V + y*np.array([L, -l]); E = np.array([x + D, 0.])
    cen = E + np.array([-D - k*h, h - k*D])
    U = lambda v: cen + s*np.array([math.sin(v), math.cos(v)])
    pth = [("seg", O, V), ("seg", V, T), ("seg", T, U(alp)), ("arc", cen, s, math.pi/2 - alp, math.pi/2 - bet), ("seg", U(bet), E)]
    tang = (np.linalg.norm(U(alp) - T), np.linalg.norm(E - U(bet)))
    res = escapes(right_triangle(math.degrees(t)), pth, reflections=True)
    Ck = p + c*G + s*(bet - alp)
    print(f"k={kf} len={res['length']:.12f} C_k={Ck:.12f} tangents m,n: {tang[0]-m:.1e},{tang[1]-n:.1e} margins: {res['max_margin']:.2e} / mirror {res['mirror_max_margin']:.2e}")
