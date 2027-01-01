"""RH5 upper bound: the s.2 polygon Q, J, T, then its mirror in the vertical through T (ends at 0), escapes and
has length 2 sin(a) f. Own code: root and f from cert_rh5.target (certified), width test from rh6_paths."""
from __future__ import annotations
import math, sys
from pathlib import Path
import numpy as np
from flint import arb
sys.path.insert(0, str(Path(__file__).resolve().parent))
import cert_rh5 as C
from rh6_paths import ratio

ok = True
for A in ["4.823", "4.824", "4.9", "5", "5.25", "5.5", "5.9"]:
    Ab = arb(A); a = Ab * C.DEG
    f, k, l = C.target(Ab)
    pred = arb("18.305") + arb("0.205") * (arb("5.9") - Ab)
    r = arb(pred.mid()) * C.DEG
    for _ in range(60):
        g, gr = C.derivs(a, r); r = arb((r - g / gr).mid())
    _, G = C.F(a, r)
    X = float(G["X"].mid()); J = tuple(float(v.mid()) for v in G["J"]); T = tuple(float(v.mid()) for v in G["T"])
    half = [(2 * X, 0.0), J, T]
    pts = half + [(2 * T[0] - x, y) for x, y in reversed(half[:-1])]
    sa = math.sin(math.radians(float(A)))
    P = np.array(pts) * sa
    L = sum(math.dist(P[i], P[i + 1]) for i in range(len(P) - 1))
    E = 2 * sa * float(f.mid())
    rr, _ = ratio(P, [], math.radians(float(A)))
    rs, _ = ratio(P * (1 - 1e-9), [], math.radians(float(A)))
    good = rr >= 1 - 1e-12 and rs < 1 and abs(L - E) < 1e-15 and abs(P[-1]).max() < 1e-15
    ok &= good
    print(f"{A:>6}: end {P[-1]}, min ratio {rr:.13f}, shrunk {rs:.10f}, length {L:.16f}, 2 sin a f {E:.16f} {'OK' if good else 'FAIL'}")
print("ALL RH5 PATHS OK" if ok else "FAIL")
