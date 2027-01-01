"""Claude: early-t orders for the direct problem on [.47, .512] at the scaled bound 2.14 (rt3_orders.py covers
[0, .47] at 2.18 and 2.3; the direct answers on [.456, .51134] are certified below 2.14, so 2.14 is what is needed
there). Same test as rt3_orders.check (masses p, w, A, B at 0, pi, t, pi + t, left down T; cases 0 early-early,
1 left early / right late, 2 left late / right early). Weights are my own: per block a float LP at the block middle
(maximise the mass with every permitted interval inside the regular 512-gon of circumradius cos(pi/512)), rounded to
integers (scale 1e6), then certified on the whole block by rt3_orders.cover (arb, bisection). Codex's irun.py adds a
fifth mass at pi + t/2, which only enlarges the family; it is not needed when these rows pass."""

import json

import numpy as np
from flint import arb
from mpmath import mpf
from scipy.optimize import linprog

import rt3_orders as R

GOAL = "2.14"
NPOLY = 512


def arrays_float(k):
    c = 1 / np.sqrt(1 + k * k)
    s = k * c
    q = c * s
    # columns p, w, A, B, T
    left = [
        np.array([[q, 0, 0, 0, 0], [c * c, 0, 0, 0, 0]]),
        np.array([[0, 0, 0, s, 0], [0, 0, 0, 0, 0]]),
        np.array([[0, q, 0, 0, 0], [0, -s * s, 0, 0, 0]]),
        np.array([[0, 0, s, 0, 0], [0, 0, -c, 0, 0]]),
        np.array([[0, 0, 0, 0, 0], [0, 0, 0, 0, -1]]),
    ]
    right = [
        np.array([[0, 0, 0, s, 0], [0, 0, 0, c, 0]]),
        np.array([[q, 0, 0, 0, 0], [s * s, 0, 0, 0, 0]]),
        np.array([[0, 0, s, 0, 0], [0, 0, 0, 0, 0]]),
        np.array([[0, q, 0, 0, 0], [0, -c * c, 0, 0, 0]]),
        np.array([[0, 0, 0, 0, 0], [-1, 0, 0, -c, 1]]),
    ]
    return left, right


def lp_row(k, i):
    th = np.arange(NPOLY) * 2 * np.pi / NPOLY
    U = np.stack([np.cos(th), np.sin(th)], 1)
    A, b = [], []
    for side, arr in enumerate(arrays_float(k)):
        late = i + side == 2
        for a in range(5):
            S = np.zeros((2, 5))
            for bb in range(a, 5):
                S = S + arr[bb]
                down = bb == 4
                if late and a == 0 and not down:
                    continue
                if (not late) and a > 0 and down:
                    continue
                A.append(U @ S)
                b.append(np.full(NPOLY, np.cos(np.pi / NPOLY)))
    A, b = np.vstack(A), np.concatenate(b)
    bounds = [(0, None)] * 4 + [(None, None)]
    if i == 1:
        bounds[1] = (
            0,
            0,
        )  # as the RT3 rows: case 1 has w = 0, case 2 has A = 0 (any choice is valid)
    if i == 2:
        bounds[2] = (0, 0)
    res = linprog(
        -np.array([1, 1, 1, 1, 0.0]), A_ub=A, b_ub=b, bounds=bounds, method="highs"
    )
    assert res.status == 0, res.message
    return -res.fun, res.x


def run(lo=470, hi=512, step=2):
    out, nb, nf = {}, 0, 0
    for j in range(lo, hi, step):
        km = (j + step / 2) / 1000
        rows, opt = [], []
        for i in range(3):
            W, x = lp_row(km, i)
            opt.append(round(W, 5))
            rows.append(
                [max(0, int(round(v * 1e6))) for v in x[:4]] + [int(round(x[4] * 1e6))]
            )
        g, bad = R.cover(rows, arb(GOAL), mpf(j) / 1000, mpf(j + step) / 1000)
        nb += g
        nf += len(bad)
        out[str(j)] = [rows, opt, g, bad]
        print(j, "lp optima", opt, "boxes", g, "fails", bad[:2], flush=True)
    # control: the same rows at goal 2.14 x 1.03 must fail somewhere
    ctl = R.cover(
        out[str(lo)][0], arb(GOAL) * arb("1.03"), mpf(lo) / 1000, mpf(lo + step) / 1000
    )
    out["control x1.03"] = ctl[0], len(ctl[1])
    out["total"] = [nb, nf]
    json.dump(out, open("direct_early_orders.json", "w"), indent=0)
    print(
        "total boxes",
        nb,
        "fails",
        nf,
        "control (boxes ok, fails)",
        out["control x1.03"],
    )


if __name__ == "__main__":
    run()
