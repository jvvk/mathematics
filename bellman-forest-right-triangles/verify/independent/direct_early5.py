"""Claude: insert.md 'Early orders' with the fifth mass V at pi + t/2 (scaled units: text masses = q x these).
Lists (local angle order, checked against engine2 below):
 left : (qp, c^2 p) @t, (sB, 0) @pi/2, (s c0 V, -s s0 V) @pi/2+t/2, (qw, -s^2 w) @pi/2+t, (sA, -cA) @pi-t, (0, -T)
 right: (s0 V, c0 V) @t/2, (sB, cB) @t, (qp, s^2 p), (sA, 0), (qw, -c^2 w), (c s0 V, -c c0 V) @pi-t/2, (0, T-p-cB)
c0 = cos(t/2), s0 = sin(t/2). Cases (insert.md): 0 both t early (V = 0), 1 right t late only (V = 0), 2 left t late,
right t and t/2 early, 3 left t late, right t early, t/2 late. Rule: with down the interval starts at or before the
first entry known early; without down it starts after the last entry known late. Known: left entry 0 is t; right
entry 0 is t/2, entry 1 is t."""
import json
import numpy as np
from flint import arb, ctx
from mpmath import mpf
from scipy.optimize import linprog
import engine2 as E
from boxes import ball

ctx.prec = 120
# per case: (left first_early, left last_late), (right first_early, right last_late); None = no such entry
RULES = {0: ((0, None), (1, None)), 1: ((0, None), (None, 1)), 2: ((None, 0), (0, None)), 3: ((None, 0), (1, 0))}


def lists(k, row, mod=None):
    p, w, A, B, V, T = row
    c = 1 / (1 + k * k).sqrt() if mod is None else 1 / np.sqrt(1 + k * k)
    s = k * c; q = c * s
    t = k.atan() if mod is None else np.arctan(k)
    c0, s0 = ((t / 2).cos(), (t / 2).sin()) if mod is None else (np.cos(t / 2), np.sin(t / 2))
    left = [(q * p, c * c * p), (s * B, 0 * B), (s * c0 * V, -s * s0 * V), (q * w, -s * s * w), (s * A, -c * A), (0 * T, -T)]
    right = [(s0 * V, c0 * V), (s * B, c * B), (q * p, s * s * p), (s * A, 0 * A), (q * w, -c * c * w),
             (c * s0 * V, -c * c0 * V), (0 * T, T - p - c * B)]
    return left, right


def permitted(case, side, n):
    fe, ll = RULES[case][side]
    for a in range(n):
        for b in range(a, n):
            down = b == n - 1
            if down and fe is not None and a > fe:
                continue
            if (not down) and ll is not None and a <= ll:
                continue
            yield a, b


def compare_engine(kf):
    k = arb(kf); c = 1 / (1 + k * k).sqrt(); s = k * c; q = c * s; t = k.atan()
    row = [arb(v) for v in ("0.9", "0.7", "0.4", "0.8", "0.6", "0.95")]
    p, w, A, B, V, T = row
    atoms = [(lambda kk: arb(0), lambda kk: q * p, "p"), (lambda kk: E.PI, lambda kk: q * w, "w"),
             (lambda kk: kk.atan(), lambda kk: q * A, "A"), (lambda kk: E.PI + kk.atan(), lambda kk: q * B, "B"),
             (lambda kk: E.PI + kk.atan() / 2, lambda kk: q * V, "V")]
    L, R, W = E.build(k, k, atoms, [], T, {"L": [], "R": []})
    left, right = lists(k, row)
    d = max(abs(float((e.vec[cc] - v[cc]).mid())) for lst, ref in ((L, left), (R, right)) for e, v in zip(lst, ref) for cc in (0, 1))
    angL = [round(float(e.mid_lo), 6) for e in L[:-1]]
    want = [round(float(x.mid()), 6) for x in (t, E.PI / 2, E.PI / 2 + t / 2, E.PI / 2 + t, E.PI - t)]
    angR = [round(float(e.mid_lo), 6) for e in R[:-1]]
    return d, angL == want, angR


def check(k, rows, goal):
    for case, row in enumerate(rows):
        row = [arb(v) for v in row]
        if any(v < 0 for v in row[:5]):
            return f"neg {case}"
        if case < 2 and row[4] != 0:
            return f"V in case {case}"
        W = sum(row[:5], arb(0))
        for side, arr in enumerate(lists(k, row)):
            for a, b in permitted(case, side, len(arr)):
                X = sum((arr[j][0] for j in range(a, b + 1)), arb(0)); Y = sum((arr[j][1] for j in range(a, b + 1)), arb(0))
                if not (W * W - goal * goal * (X * X + Y * Y) > 0):
                    return f"case {case} side {side} [{a},{b}]"
    return "ok"


def cover(rows, goal, lo, hi, n0=8, maxd=14):
    good, bad, st = 0, [], [(lo + (hi - lo) * i / n0, lo + (hi - lo) * (i + 1) / n0, 0) for i in range(n0)]
    while st:
        k0, k1, d = st.pop()
        r = check(ball(k0, k1), rows, goal)
        if r == "ok":
            good += 1
        elif d < maxd:
            st += [(k0, (k0 + k1) / 2, d + 1), ((k0 + k1) / 2, k1, d + 1)]
        else:
            bad.append((float(k0), float(k1), r))
            if len(bad) > 3:
                break
    return good, bad


def lp_row(k, case, npoly=512):
    th = np.arange(npoly) * 2 * np.pi / npoly
    U = np.stack([np.cos(th), np.sin(th)], 1)
    I6 = np.eye(6)
    vecs = lists(k, [I6[i] for i in range(6)], mod=np)
    A, b = [], []
    for side, arr in enumerate(vecs):
        for a, bb in permitted(case, side, len(arr)):
            S = np.array([sum(arr[j][0] for j in range(a, bb + 1)), sum(arr[j][1] for j in range(a, bb + 1))])
            A.append(U @ S); b.append(np.full(npoly, np.cos(np.pi / npoly)))
    bounds = [(0, None)] * 5 + [(None, None)]
    if case < 2:
        bounds[4] = (0, 0)
    res = linprog(-np.array([1, 1, 1, 1, 1, 0.0]), A_ub=np.vstack(A), b_ub=np.concatenate(b), bounds=bounds, method="highs")
    assert res.status == 0
    return -res.fun, res.x


def run(lo=470, hi=512, step=2, goal="2.14"):
    out, nb, nf = {}, 0, 0
    for j in range(lo, hi, step):
        km = (j + step / 2) / 1000
        rows, opt = [], []
        for case in range(4):
            W, x = lp_row(km, case)
            opt.append(round(W, 5))
            rows.append([max(0, int(round(v * 1e6))) for v in x[:5]] + [int(round(x[5] * 1e6))])
        g, bad = cover(rows, arb(goal), mpf(j) / 1000, mpf(j + step) / 1000)
        nb += g; nf += len(bad)
        out[str(j)] = [rows, opt, g, bad]
        print(j, opt, g, bad[:1], flush=True)
    return out, nb, nf


if __name__ == "__main__":
    for kf in ("0.47", "0.505", "0.512"):
        print("engine vs lists", kf, compare_engine(kf))
    out, nb, nf = run()
    j0 = "510"
    ctl = cover(out[j0][0], arb("2.14") * arb("1.02"), mpf("0.510"), mpf("0.512"))
    # rule control: case 3 rows checked under case 2's rule (t/2 early) must fail
    R3 = RULES[3]; RULES[3] = RULES[2]; ctl2 = check(ball(mpf("0.511"), mpf("0.511")), out[j0][0], arb("2.14")); RULES[3] = R3
    out["control goal x1.02"] = [ctl[0], len(ctl[1])]
    out["control case 3 under case 2 rule"] = ctl2
    out["total"] = [nb, nf]
    json.dump(out, open("direct_early5.json", "w"), indent=0)
    print("total", nb, "fails", nf, "controls", out["control goal x1.02"], ctl2)
