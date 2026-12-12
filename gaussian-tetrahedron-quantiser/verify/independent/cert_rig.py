"""Independent second chain for 0.7 <= m <= 5.5 (Claude, R45). EVIDENCE, NOT A CERTIFICATE: it uses Arb balls, but some
endpoints are converted to nearest-rounded floats and covered by a fixed allowance SAFE that is not proved (paper, Section 8).

Intended statement: for every node m_j in the plan and EVERY U in (S^2)^4,
   W(m_j e;U) <= B_j := E lambda_j(Y) + 4 * UB_j,   UB_j >= sup_theta Psi_j(theta),
and B_j <= T(m_j) - eta_j with eta_j larger than the convex-interpolation loss c_a (b-a)^2/8 of both adjacent intervals
(the convex interpolation lemma of the paper, Section 3). Hence W(me;U) < T(m) = sqrt(m^2 + w^2) for all m in [m_first, m_last] and all U.

Ingredients (paper, Sections 3 and 5):
 (S) soft cover: max_i x_i <= lambda + sum_i (x_i - lambda)_+ for any real lambda; take lambda = lambda(Y), Y = m e + G.
 (R) axial symmetry: Y and lambda are invariant under rotations about e, so E(<Y,u> - lambda(Y))_+ = Psi(theta), theta = polar angle.
 (L) |Psi(t1) - Psi(t2)| <= E|<Y, u1 - u2>| <= |t1 - t2| sqrt(1 + m^2)   (|u1-u2| <= |t1-t2|, E<Y,v>^2 <= 1 + m^2 for |v| = 1).
 (P) exact inner 2-D integral (paper, Lemma 3.6): Psi(theta) = int 2a F(s^2/2, T(y)/2)_+ phi(y - m) dy, s = sin(theta)/(2a),
     T(y) = s^2 + (cos(theta) y - b y^2 - c y - d)/a, F(al, be) = E(N_be - M_al - 1)_+ (M, N independent Poisson).
     F is increasing in be (N_be stochastically increasing) and F(al, be) <= be.
 (Q) upper Riemann sum: on a cell [yl, yr], integrand <= 2a F(al, Tmax/2) phi_max (both factors maximised separately).
     F series: F = sum_{k>=1} P(M = k-1) h_k(be), h_k(be) = E(N_be - k)_+ <= be, truncation tail <= be P(M >= K+1).
     Tails |y - m| > R: integrand <= a T_+ phi(y - m) and T <= s^2 + (|cos - c| |y| + |d|)/a.
Usage: python3 cert_rig.py certify | status [nodes]     (progress in cert_rig_progress.json, resumable per node)."""
from __future__ import annotations
import json, math, sys, time, pathlib
from fractions import Fraction
from flint import arb, ctx
ctx.prec = 80
HERE = pathlib.Path(__file__).parent
PROG = HERE / "cert_rig_progress.json"
PI = arb.pi()
W2 = 12 * (arb(-1) / 3).acos() ** 2 / PI ** 3
SQ2PI = (2 * PI).sqrt()

SAFE = 1e-10  # covers round-to-nearest float conversion of arb endpoints

def A(q) -> arb:  # exact rational -> arb
    q = Fraction(q); return arb(q.numerator) / arb(q.denominator)

def phi(x: arb) -> arb: return (-(x * x) / 2).exp() / SQ2PI

def F_upper(al: arb, be: arb) -> arb:
    """Ball containing an upper bound for F(al, be) (be >= 0); returns arb whose upper() is a rigorous bound."""
    if be.upper() <= 0: return arb(0)
    K = int(float(al.mid()) + 12 * math.sqrt(float(al.mid()) + 1) + 30)
    eb = (-be).exp(); pm = (-al).exp(); cum = arb(0); s0 = arb(0); s1 = arb(0); term = arb(1); tot = arb(0)
    for j in range(K + 1):
        k = j + 1
        s0 += term; s1 += (k - 1) * term; term = term * be / k
        h = be - k + eb * (k * s0 - s1)            # = E(N_be - k)_+ >= 0 exactly
        if h.upper() > 0: tot += pm * arb(h.upper())  # h = E(N_be - k)_+ >= 0 exactly; use its upper end
        cum += pm; pm = pm * al / k
    tail = be * (1 - cum)                            # P(M >= K+1) = 1 - cum; h_k <= be for k > K+1
    return tot + arb(max(float(tail.upper()), 0.0))

def psi_upper(theta: float, m: Fraction, a: Fraction, b: Fraction, c: Fraction, d: Fraction, ncell: int = 600,
              R: int = 9) -> float:
    """Rigorous upper bound on Psi(theta) (theta an exact float)."""
    th = arb(theta); sn, ct = th.sin(), th.cos()
    aa, bb, cc, dd, mm = A(a), A(b), A(c), A(d), A(m)
    s = sn / (2 * aa); al = s * s / 2
    def T(y: arb) -> arb: return s * s + (ct * y - bb * y * y - cc * y - dd) / aa
    lo, hi = m - R, m + R; h = Fraction(2 * R, ncell); tot = arb(0)
    yv = None
    if b > 0: yv = (ct - cc) / (2 * bb)              # vertex of the concave quadratic T
    for i in range(ncell):
        yl, yr = lo + i * h, lo + (i + 1) * h
        Yl, Yr = A(yl), A(yr)
        tm = max(T(Yl).upper(), T(Yr).upper())
        if yv is not None and (yv.upper() >= Yl.lower()) and (yv.lower() <= Yr.upper()):
            tm = max(tm, T(yv).upper())
        if tm <= 0: continue
        if yl <= m <= yr: pmx = phi(arb(0))
        elif yr < m: pmx = phi(Yr - mm)
        else: pmx = phi(Yl - mm)
        fu = F_upper(al, arb(tm) / 2)
        tot += A(h) * 2 * aa * fu * pmx
    # tails |z| > R, z = y - m: integrand <= (a s^2 + |ct - c| (m + |z|) + |d|) phi(z)
    k1 = aa * s * s + abs(ct - cc) * mm + abs(dd); k2 = abs(ct - cc)
    Rb = arb(R); tailP = (Rb / arb(2).sqrt()).erfc()   # = 2 P(Z > R)
    tot += k1 * tailP + k2 * 2 * phi(Rb)
    return float(tot.upper())

def node_cert(m: Fraction, lam: list[Fraction], spare: float, ncell: int) -> dict:
    """Lipschitz branch-and-bound over theta in [0, pi]; returns rigorous UB of sup Psi."""
    a, b, c, d = lam
    Lip = math.sqrt(1 + float(m) ** 2) * (1 + 1e-12)
    n0 = 64; pif = float(PI.upper())                   # cover [0, pi_upper] (superset of [0, pi])
    pts = [pif * i / n0 for i in range(n0 + 1)]
    vals = {t: psi_upper(t, m, a, b, c, d, ncell) for t in pts}
    cells = list(zip(pts, pts[1:])); best = 0.0; nev = len(pts)
    gmax = max(vals.values()); cap = gmax + spare
    while cells:
        l, r = cells.pop()
        ub = max(vals[l], vals[r]) + Lip * (r - l) / 2
        if ub <= cap: best = max(best, ub); continue
        mid = (l + r) / 2; vals[mid] = psi_upper(mid, m, a, b, c, d, ncell); nev += 1
        gmax = max(gmax, vals[mid]); cap = gmax + spare
        cells += [(l, mid), (mid, r)]
    return {"UB": best, "gmax": gmax, "evals": nev}

# ---------------------------------------------------------------- driver
NCELL = 12000

def T_lower(m: Fraction) -> float: return float((A(m) ** 2 + W2).sqrt().lower())

def loss_upper(a: Fraction, b: Fraction) -> float:
    """Upper bound on c_a (b - a)^2 / 8, c_a = w^2 / (a^2 + w^2)^{3/2} = sup of T'' on [a, b] (T'' decreasing)."""
    ca = W2 / (A(a) ** 2 + W2) ** arb(1.5)
    return float((ca * A(b - a) ** 2 / 8).upper())

def load() -> dict: return json.loads(PROG.read_text()) if PROG.exists() else {"nodes": {}}

def save(st: dict) -> None:
    tmp = PROG.with_suffix(".tmp"); tmp.write_text(json.dumps(st, indent=1)); tmp.replace(PROG)

def nodes_and_need(keys: list[str]) -> list[tuple[str, Fraction, float]]:
    ms = [Fraction(k) for k in keys]
    out = []
    for i, m in enumerate(ms):
        need = 0.0
        if i > 0: need = max(need, loss_upper(ms[i - 1], m))
        if i + 1 < len(ms): need = max(need, loss_upper(m, ms[i + 1]))
        out.append((keys[i], m, need))
    return out

def certify(keys: list[str]) -> None:
    pp = HERE / "lambda_plan.json"; plan = json.loads(pp.read_text()) if pp.exists() else {}
    for k, v in json.loads((HERE / "r40_cert_progress.json").read_text())["anchors"].items():
        plan.setdefault(k, {"x": v["x"], "float_margin": v["margin"]})
    st = load()
    for key, m, need in nodes_and_need(keys):
        if key in st["nodes"]:
            r0 = st["nodes"][key]; r0["need"] = need; r0["ok"] = r0["margin"] > need + SAFE; save(st)
            if r0["ok"]: continue
        lam = [Fraction(v).limit_denominator(10 ** 6) for v in plan[key]["x"]]
        a, b, c, d = lam; assert a > 0 and b >= 0
        Elam = float((2 * A(a) + A(b) * (1 + A(m) ** 2) + A(c) * A(m) + A(d)).upper())
        Tl = T_lower(m)
        spare = max((plan[key]["float_margin"] - need - 4 * 0.0004) / 4 * 0.8, 2e-4)
        t0 = time.time(); r = node_cert(m, lam, spare, NCELL)
        B = Elam + 4 * r["UB"]
        rec = {"m": str(m), "lambda": [str(q) for q in lam], "Elam_upper": Elam, "supPsi_upper": r["UB"], "B": B,
               "T_lower": Tl, "margin": Tl - B, "need": need, "ok": Tl - B > need + SAFE, "evals": r["evals"],
               "secs": round(time.time() - t0, 1)}
        st["nodes"][key] = rec; save(st)
        print(f"node m={key}: B={B:.6f} T>={Tl:.6f} margin {Tl-B:+.6f} need {need:.6f} {'OK' if rec['ok'] else 'FAIL'} "
              f"({rec['evals']} evals, {rec['secs']}s)", flush=True)

def status(keys: list[str]) -> None:
    st = load(); needs = {k: n for k, _, n in nodes_and_need(keys)}
    for k in keys:
        if k in st["nodes"]: st["nodes"][k]["need"] = needs[k]; st["nodes"][k]["ok"] = st["nodes"][k]["margin"] > needs[k] + SAFE
    done = [k for k in keys if k in st["nodes"]]
    print(f"{len(done)}/{len(keys)} nodes done; all ok so far: {all(st['nodes'][k]['ok'] for k in done)}")
    for k in done:
        r = st["nodes"][k]; print(f"  m={k}: margin {r['margin']:+.6f} need {r['need']:.6f} {'OK' if r['ok'] else 'FAIL'}")
    if len(done) < len(keys) or not all(st["nodes"][k]["ok"] for k in done): sys.exit(1)

if __name__ == "__main__":
    keys = sys.argv[2:] or "0.7 0.8 0.9 1.0 1.2 1.4 1.7 2.0 2.5 3.0 3.5 4.0 4.5 5.0 5.5".split()
    {"certify": certify, "status": status}[sys.argv[1]](keys)
    if sys.argv[1] == "certify": status(keys)
