"""Claude independent recheck of Codex R45 (A12) band certificate: own float evaluator (r40 softcover3d F + scipy quad),
recompute every polygon vertex value, the node bound E lambda + 4 max, and the interpolation chain (Lemma I losses)."""
import json, math, sys, pathlib
from fractions import Fraction as Q
from scipy import integrate
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); from softcover3d import F
W2 = 12 * math.acos(-1/3) ** 2 / math.pi ** 3
def psi_rt(r, t, m, a, b, c, d):
    s = r / (2 * a)
    def f(y):
        T = s * s + (t * y - b * y * y - c * y - d) / a
        return 0.0 if T <= 0 else 2 * a * F(s * s / 2, T / 2) * math.exp(-(y - m) ** 2 / 2) / math.sqrt(2 * math.pi)
    v, _ = integrate.quad(f, m - 12, m + 12, limit=400, epsabs=1e-13, epsrel=1e-11, points=[m]); return v
def vert(p, q):
    if q is None: return (1 / p, -1.0)
    return ((p + q) / (1 + p * q), (1 - p * q) / (1 + p * q))
PS = ["0",".08",".16",".25",".36",".48",".62",".8","1.05","1.4","2","3","5"]  # default list in certify_band.py
rows = json.load(open(pathlib.Path(__file__).resolve().parent.parent / "band-0.7-5.5" / "certified_band_rows.json"))
nodes = []
worst = 0
for R in rows:
    m = float(R["m"]); a, b, c, d = map(float, R["x"]); P = [float(p) / m for p in R.get("P", PS)]  # Codex stores p*m (certify_band.py: P = p/m)
    vs = [vert(P[j], P[j + 1] if j + 1 < len(P) else None) for j in range(len(P))]
    mine = [psi_rt(r, t, m, a, b, c, d) for r, t in vs]
    theirs = [float(v) for v in R["values_certified"]]
    dev = max(abs(x - y) for x, y in zip(mine, theirs)); worst = max(worst, dev)
    B = 2 * a + b * (1 + m * m) + c * m + d + 4 * max(mine); T = math.sqrt(m * m + W2); Bc = float(Q(R["F_certified"]))
    nodes.append((m, B, T))
    print(f"m={m}: {len(vs)} vertices, max |mine - Codex| = {dev:.2e}, bound {B:.6f}, target {T:.6f}, margin {T-B:+.6f}, Codex F {Bc:.6f}")
print("worst vertex deviation", worst)
for (m1, B1, T1), (m2, B2, T2) in zip(nodes, nodes[1:]):
    loss = W2 / (m1 * m1 + W2) ** 1.5 * (m2 - m1) ** 2 / 8
    ok = min(T1 - B1, T2 - B2) > loss
    print(f"[{m1}, {m2}] loss {loss:.6f} min margin {min(T1-B1, T2-B2):.6f} {'OK' if ok else 'FAIL'}")
ok_all = worst < 1e-9 and all(min(T1 - B1, T2 - B2) > W2 / (m1 * m1 + W2) ** 1.5 * (m2 - m1) ** 2 / 8
                               for (m1, B1, T1), (m2, B2, T2) in zip(nodes, nodes[1:]))
assert len(nodes) == 9, len(nodes)
print("A12 RECHECK", "PASS" if ok_all else "FAIL", "(vertex deviation threshold 1e-9)")
sys.exit(0 if ok_all else 1)
