"""Figure for Paper B: shortest escape paths of six rhombi, in width units (lengths divided by sin a).

Each path is rebuilt from the formulas of the theorem (rounds 1-3) or read from the round-6 witness CSV, and its
length is asserted against the tabulated value of E / sin a before drawing. Run: python3 make_fig_paths.py
"""

from __future__ import annotations

import csv
import math
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import brentq, fsolve

HERE = Path(__file__).resolve().parent
ROUTE6 = HERE.parent / "verify" / "certificates" / "RH6" / "paths"
D = math.pi / 180


def u(t: float) -> np.ndarray:
    return np.array([math.cos(t), math.sin(t)])


def v(t: float) -> np.ndarray:
    return np.array([-math.sin(t), math.cos(t)])


def arc(c: np.ndarray, t0: float, t1: float, n: int = 60) -> list[np.ndarray]:
    return [c + u(t) for t in np.linspace(t0, t1, n)]


def complete(half: list[np.ndarray], axis: float) -> np.ndarray:
    """Half path ending on or left of... append its mirror in the vertical line x = axis, reversed."""
    H = np.array(half)
    M = H[::-1].copy()
    M[:, 0] = 2 * axis - M[:, 0]
    return np.vstack([H, M])


def length(P: np.ndarray) -> float:
    return float(np.sum(np.hypot(*np.diff(P, axis=0).T)))


def round1(A: float) -> np.ndarray:
    al = A * D
    h = al / 2
    b = math.pi / 2 - h
    p = b - al
    S, C = math.sin(b), math.cos(b)
    if A < 36.374099323568:  # two segments per half
        d = math.atan(-math.cos(b + p) / (2 * math.sin(al) + math.sin(b + p)))
        x, y = p - d, p + d
        M = np.array(
            [
                [math.sin(p + x), 2 * math.sin(y) * math.cos(p)],
                [math.sin(b + x), math.sin(b + y)],
            ]
        )
        L, R = np.linalg.solve(M, [1, 1])
        Dl = 2 * (L * math.sin(x) + R * math.sin(y))
        Q = np.array([Dl / 2, 0])
        Hp = Q + L * v(x)
        T = Hp + R * v(y)
        half = [Q, Hp, T]
        Mval = 2 * (2 * math.sin(d) + math.cos(y) / S)  # (3) with a = y
        return complete(half, 0.0), Mval

    def parts(x):
        d = max(p - x, 0.0)
        y = x + 2 * d
        a = b - math.acos(2 * S * math.sin(x))
        Dl = (2 * math.cos(d) - 1) / math.cos(x)
        q = math.tan((b - a) / 2)
        X = C + S * q
        return d, y, a, Dl, q, X

    def F(x):
        d, y, a, Dl, q, X = parts(x)
        return 2 * X - Dl

    x = math.pi / 6 if F(math.pi / 6) >= 0 else brentq(F, 0.2, math.pi / 6, xtol=1e-15)
    d, y, a, Dl, q, X = parts(x)
    P = np.array([-Dl / 2, 0])
    Q = -P
    Hp = P + u(y) - math.tan(d / 2) * v(y)
    T = P + u(a) + q * v(a)
    half = [Q, Hp] + arc(P, y, a) + [T]
    Mval = 2 * (2 * math.sin(d) + a - y + math.cos(a) / S)
    return complete(half, 0.0), Mval


def vee(A: float) -> np.ndarray:
    l = math.pi / 6 - A * D / 2
    s = 1 / math.cos(l)
    P = np.array([[0, 0], [s / 2, s * math.sqrt(3) / 2], [s, 0]])
    return P, 2 / math.cos(l)


def top(a, t):
    b = math.pi / 2 - a / 2
    q = math.tan((b - t - a) / 2)
    return b, math.cos(b) + q * math.sin(b), math.sin(b) - q * math.cos(b)


def round2(A: float, guess) -> np.ndarray:
    a = A * D
    b = math.pi / 2 - a / 2
    S, C = math.sin(b), math.cos(b)

    def Fs(t, d, x):
        _, X, Y = top(a, t)
        y = t + d
        e = t - a - x
        return (
            y
            - x
            + 2 * (math.sin(e) - e + math.sin(d) - d)
            + X * (2 * math.sin(x) - math.sin(y))
            + Y * math.cos(y)
        )

    def grad(z):
        eps = 1e-7
        return [
            (Fs(*(z + eps * np.eye(3)[i])) - Fs(*(z - eps * np.eye(3)[i]))) / (2 * eps)
            for i in range(3)
        ]

    t, d, x = fsolve(grad, np.array(guess) * D, xtol=1e-14)
    _, X, Y = top(a, t)
    e = t - a - x
    r, s = t - d, x + 2 * e
    Q = np.array([2 * X, 0])
    J = u(s) - math.tan(e / 2) * v(s)
    H0 = u(r) + math.tan(d / 2) * v(r)
    T = np.array([X, Y])
    half = [Q, J] + arc(np.zeros(2), s, r) + [H0, T]
    return complete(half, X), 2 * Fs(t, d, x)


def round3(A: float) -> np.ndarray:
    a = A * D

    def B(t):
        _, X, _ = top(a, t)
        return 2 * X * math.cos(t - 2 * a) - 1

    c = (30.13966 - 0.14 * (A - 6.6)) * D
    f = brentq(B, c - 0.02 * D, c + 0.02 * D, xtol=1e-16)
    _, X, Y = top(a, f)
    J = u(f - a / 2) / math.cos(a / 2)
    Q = np.array([2 * X, 0])
    T = np.array([X, Y])
    P = complete([Q, J, T], X)
    return P, length(P)


def round6(stem: str) -> np.ndarray:
    a = float(stem) * D
    pts: list[np.ndarray] = []
    with (ROUTE6 / f"{stem}.csv").open() as fh:
        for row in csv.DictReader(fh):
            x, y = float(row["x"]), float(row["y"])
            if row["step"] == "arc":
                c = np.array([float(row["center_x"]), float(row["center_y"])])
                p0 = pts[-1] - c
                R = math.hypot(*p0)
                phi0 = math.atan2(p0[1], p0[0])
                sw = float(row["sweep_radians"])
                pts += [c + R * u(phi0 + s) for s in np.linspace(0, sw, 40)[1:]]
            else:
                pts.append(np.array([x, y]))
    P = np.array(pts) / math.sin(a)
    return P, length(P)


PANELS = [
    ("50", lambda: round1(50), 1.562377438849 / math.sin(50 * D)),
    ("35", lambda: round1(35), 1.194342923248 / math.sin(35 * D)),
    ("20", lambda: vee(20), 0.727940468532 / math.sin(20 * D)),
    ("8.5", lambda: round2(8.5, (28.175951, 6.793182, 19.184189)), 2.2178704536),
    ("6.5", lambda: round3(6.5), 2.23108359401314),
    ("1", lambda: round6("1"), 2.270873632122459),
]


def main() -> None:
    fig, axes = plt.subplots(2, 3, figsize=(10, 4.6))
    for ax, (label, build, M) in zip(axes.flat, PANELS):
        P, Mclaim = build()
        assert abs(length(P) - M) < 2e-6 * M, (label, length(P), M)
        assert abs(Mclaim - M) < 1e-9, (label, Mclaim, M)
        P = P - P.min(axis=0)
        ax.plot(P[:, 0], P[:, 1], color="#c0392b", lw=1.4)
        ax.plot(P[[0, -1], 0], P[[0, -1], 1], "o", color="#c0392b", ms=3)
        ax.set_aspect("equal")
        ax.set_xlim(-0.05, 1.2)
        ax.set_ylim(-0.05, 1.05)
        ax.axis("off")
        ax.set_title(rf"$\alpha={label}^\circ$, $E/\sin\alpha={M:.6f}$", fontsize=9)
    fig.tight_layout()
    fig.savefig(HERE / "fig_paths.pdf")
    vis = HERE.parent / "visual.svg"  # the release folder's README header
    fig.savefig(vis)
    svg = vis.read_text()
    svg = svg[svg.index("<svg") :].replace("xlink:href", "href")  # embeddable: no prolog, SVG 2 href
    vis.write_text(svg)
    print("wrote fig_paths.pdf and ../visual.svg")


if __name__ == "__main__":
    main()
