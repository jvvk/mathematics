"""Claude's independent float recheck of Codex R47 band nodes (shares no evaluation code with band.py).
Inner: E(B-Q)_+ with Q=|X'-(s,0)|^2/2, s=r/(2a), by the radial formula
  int_0^{sqrt(2B)} (B-rho^2/2) rho exp(-(rho-s)^2/2) i0e(rho s) d rho   (Gauss-Legendre, 80 nodes)
Outer: 6-point Gauss-Legendre on every slab (Codex: 1-point midpoint + error bound).
E lambda by scipy quad of the slab formula. Slabs rebuilt from band_plan.json coefficients (definition of the cover)."""
import json, sys, math
from fractions import Fraction as Q
import numpy as np
from scipy.special import i0e, ndtr
from pathlib import Path

D = Path(sys.argv[1])
plan = json.loads((D/'band_plan.json').read_text()); prog = json.loads((D/'band_progress.json').read_text())['nodes']
w2 = 12*math.acos(-1/3)**2/math.pi**3

def slabs(m, co, n=1600):
    m = Q(str(m)); h = Q(16, n); lo = m-8; C = np.array(co[:6]); Dd = np.array(co[6:]); out = []
    rd = lambda x: Q(str(round(float(x), 12)))
    for j in range(n):
        l = lo+j*h; u = l+h; z = float((l+u)/2)
        a = max(.045, np.polynomial.polynomial.polyval(z, Dd))
        b = np.polynomial.polynomial.polyval(z, np.arange(1, 6)*C[1:])
        c = np.polynomial.polynomial.polyval(z, C)-b*z
        out.append((float(l), float(u), float(rd(a)), float(rd(b)), float(rd(c))))
    return np.array(out)

xg, wg = np.polynomial.legendre.leggauss(80); xo, wo = np.polynomial.legendre.leggauss(6)

def inner(B, s):
    """B, s arrays (same shape); returns E(B-Q)_+ ."""
    B = np.maximum(B, 0); R = np.sqrt(2*B)
    rho = (xg+1)/2*R[..., None]; wt = wg*R[..., None]/2
    f = (B[..., None]-rho**2/2)*rho*np.exp(-(rho-s[..., None])**2/2)*i0e(rho*s[..., None])
    return np.sum(wt*f, -1)

KEYS = sys.argv[2:] or ['0.45', '0.475', '0.5', '0.55', '0.6', '0.65', '0.7']
fails = 0
for key in KEYS:
    m = float(key); S = slabs(key, list(map(float, plan[key]['coefficients'])))
    l, u, a, b, c = S.T
    y = (l+u)[:, None]/2 + (u-l)[:, None]/2*xo[None, :]; wy = (u-l)[:, None]/2*wo[None, :]
    P = ndtr(u-m)-ndtr(l-m); EY = m*P + (np.exp(-(l-m)**2/2)-np.exp(-(u-m)**2/2))/np.sqrt(2*np.pi)
    El = np.sum((2*a+c)*P + b*EY)
    node = prog[key]; worst = -1; maxv = 0; maxcap = 0
    for v in node['vertices']:
        r = float(Q(v['r'])); t = float(Q(v['t']))
        aa = a[:, None]; s = np.full(y.shape, r/(2*aa)) if False else np.broadcast_to(r/(2*aa), y.shape)
        B = r*r/(8*aa*aa) + ((t-b[:, None])*y - c[:, None])/(2*aa)
        g = 2*aa*inner(B, s)*np.exp(-(y-m)**2/2)/np.sqrt(2*np.pi)
        psi = np.sum(wy*g)
        # outside |y-m|<=8 lambda=0: E(r X1 + t y)_+ ~ negligible (<1e-14); ignored in float check
        cap = float(Q(v['cap'])); maxv = max(maxv, psi); maxcap = max(maxcap, cap)
        worst = max(worst, psi-cap)  # must be < 0: cap is an upper bound
    Bmine = El + 4*maxv; Bcap = float(Q(node['B_cap'])); T = math.sqrt(m*m+w2)
    print(f"m={key}: E lambda mine {El:.10f} vs Codex {node['Elambda'][:16]}; max vertex psi mine {maxv:.10f} vs max cap {maxcap:.10f}")
    assert len(node['vertices']) == 128
    if not (worst < 0 and T - Bmine > 0): fails += 1
    print(f"   max(psi_mine - cap) over 128 vertices = {worst:.3e} (must be < 0); my bound {Bmine:.10f}, Codex B_cap {Bcap:.10f}, target {T:.10f}; my margin {T-Bmine:+.6f}")
print("A14 RECHECK", len(KEYS), "nodes:", "PASS" if fails == 0 else f"FAIL ({fails})")
sys.exit(0 if fails == 0 else 1)
