"""Draws visual.svg: six minimizing escape paths, each in its right triangle (hypotenuse one) at the rotation where
it fits most nearly, i.e. where the three support lines of the path form the smallest triangle of that shape.
The path polylines come from the round-4 certificate's own path builders (verify/certificates/RT4/examples4.py),
used as data; the placement and the drawing are computed here. Run from paper/: python3 make_visual.py"""

import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
RT4 = os.path.join(HERE, "..", "verify", "certificates", "RT4")

# (label row, k, builder, argument, escape length rounded from the certified enclosure in examples4.log)
EXAMPLES = [
    ("direct", 0.24, "direct", 0, 0.4811368),
    ("direct", 0.36, "direct", 7, 0.6768308),
    ("direct", 0.50, "direct", 17, 0.8512726),
    ("both", 0.358, "small", (1, 1), 0.6834380),
    ("both", 0.69, "large", "P", 0.9568288),
    ("both", 0.968, "large", "Z", 0.9516847),
]


def paths() -> list[np.ndarray]:
    sys.path[:0] = [os.path.join(RT4, "round3"), RT4]
    cwd = os.getcwd()
    os.chdir(RT4)
    try:
        import examples4 as X

        out = []
        for _, k, b, arg, _ in EXAMPLES:
            if b == "direct":
                out.append(np.asarray(X.direct(k, arg), float))
            elif b == "small":
                out.append(np.asarray(X.small(k, arg[0], arg[1]), float))
            else:
                out.append(np.asarray(X.large(k, arg), float))
        return out
    finally:
        os.chdir(cwd)


def normals(k: float, a: float) -> list[np.ndarray]:
    """outward side normals of the triangle (weighted by side length), rotated by a, as in examples4.check"""
    return [
        np.array([X * math.cos(a) + Y * math.sin(a), Y * math.cos(a) - X * math.sin(a)])
        for X, Y in [(1, k), (-1, 1 / k), (0, -k - 1 / k)]
    ]


def placement(
    P: np.ndarray, k: float, mirror: bool
) -> tuple[np.ndarray, np.ndarray, float]:
    """best rotation (smallest support sum) over direct copies, and over mirror copies too when allowed;
    returns the drawn path, the triangle vertices and the support sum (1 means the path just fails to fit)"""
    best = None
    for Q in [P, P * [-1, 1]] if mirror else [P]:
        for a in np.linspace(0, 2 * math.pi, 7201):
            ns = normals(k, a)
            h = [float(np.max(Q @ n)) for n in ns]
            if best is None or sum(h) < best[0]:
                best = (sum(h), Q, ns, h)
    H, Q, ns, h = best
    V = []
    for i, j in [(0, 1), (1, 2), (2, 0)]:
        A = np.array([ns[i], ns[j]])
        V.append(np.linalg.solve(A, [h[i], h[j]]))
    V = np.array(V)
    hyp = ns[2] / np.linalg.norm(
        ns[2]
    )  # outward normal of the hypotenuse: turn it to point down
    ang = math.atan2(-hyp[0], -hyp[1])
    R = np.array([[math.cos(ang), -math.sin(ang)], [math.sin(ang), math.cos(ang)]])
    Q, V = Q @ R.T, V @ R.T
    return Q, V, H


def svg(PS: list[np.ndarray]) -> str:
    W, Hh = 1200, 730
    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{Hh}" viewBox="0 0 {W} {Hh}">',
        '<rect width="100%" height="100%" fill="#ffffff"/>',
        '<g font-family="Helvetica, Arial, sans-serif">',
    ]
    rows = {
        "direct": ("Rotations and translations only", 60),
        "both": ("Reflections allowed as well", 400),
    }
    for r, (title, y0) in rows.items():
        out.append(
            f'<text x="40" y="{y0 - 18}" font-size="21" font-weight="bold" fill="#1d3557">{title}</text>'
        )
    col = {"direct": 0, "both": 0}
    for (row, k, _, _, E), P in zip(EXAMPLES, PS):
        Q, V, H = placement(P, k, row == "both")
        assert H > 0.99999, (
            row,
            k,
            H,
        )  # the path does not fit: support sum at least 1 at every rotation
        length = np.linalg.norm(np.diff(P, axis=0), axis=1).sum()
        assert abs(length - E) < 1e-6, (row, k, length, E)
        x0, y0 = 40 + 380 * col[row], rows[row][1]
        col[row] += 1
        lo, hi = V.min(0), V.max(0)
        sc = min(340 / (hi[0] - lo[0]), 200 / (hi[1] - lo[1]))

        def pt(p):
            return f"{x0 + 10 + (p[0] - lo[0]) * sc:.2f},{y0 + 40 + (hi[1] - p[1]) * sc:.2f}"

        out.append(
            f'<polygon points="{" ".join(pt(v) for v in V)}" fill="#eef3ee" stroke="#2d6a4f" '
            'stroke-width="2"/>'
        )
        out.append(
            f'<polyline points="{" ".join(pt(p) for p in Q)}" fill="none" stroke="#c1121f" '
            'stroke-width="3" stroke-linejoin="round"/>'
        )
        for p in (Q[0], Q[-1]):
            x, y = pt(p).split(",")
            out.append(f'<circle cx="{x}" cy="{y}" r="4" fill="#c1121f"/>')
        t = math.degrees(math.atan(k))
        out.append(
            f'<text x="{x0 + 10}" y="{y0 + 272}" font-size="16" fill="#222">'
            f"k = {k:g} (t = {t:.1f}°), length {E:.7f}</text>"
        )
    out.append("</g></svg>")
    return "\n".join(out)


def support_sum(P: np.ndarray, k: float, us: np.ndarray) -> np.ndarray:
    """G(u): the sum of the three supports of the path at the rotated, side-weighted normals"""
    return np.array([sum(float(np.max(P @ n)) for n in normals(k, u)) for u in us])


def figures(PS: list[np.ndarray]) -> None:
    """paper figures: fig_paths.pdf (the six examples) and fig_support.pdf (the support test for one path)"""
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    plt.rcParams.update({"font.size": 9, "font.family": "serif"})
    fig, axs = plt.subplots(2, 3, figsize=(6.6, 3.5))
    for ax, (row, k, _, _, E), P in zip(axs.flat, EXAMPLES, PS):
        Q, V, _ = placement(P, k, row == "both")
        ax.fill(*np.vstack([V, V[:1]]).T, color="#eef3ee", ec="#2d6a4f", lw=1)
        ax.plot(*Q.T, color="#c1121f", lw=1.4)
        ax.plot(*np.array([Q[0], Q[-1]]).T, "o", color="#c1121f", ms=2.5)
        name = "$E_+$" if row == "direct" else r"$E_{\rm both}$"
        ax.set_title(f"{name}, $k={k:g}$: {E:.5f}", fontsize=8.5)
        ax.set_aspect("equal")
        ax.axis("off")
    fig.tight_layout(pad=0.3)
    fig.savefig(os.path.join(HERE, "fig_paths.pdf"))
    plt.close(fig)

    k, P = EXAMPLES[2][1], PS[2]
    Q, V, H = placement(P, k, False)
    fig, (a1, a2) = plt.subplots(
        1, 2, figsize=(6.6, 2.4), gridspec_kw={"width_ratios": [1, 1.25]}
    )
    a1.fill(*np.vstack([V, V[:1]]).T, color="#eef3ee", ec="#2d6a4f", lw=1)
    a1.plot(*Q.T, color="#c1121f", lw=1.4)
    for i, j in [
        (0, 1),
        (1, 2),
        (2, 0),
    ]:  # the point of the path nearest each side is a contact point
        d, e = V[i], V[j] - V[i]
        nrm = np.array([e[1], -e[0]]) / np.linalg.norm(e)
        dist = np.abs((Q - d) @ nrm)
        a1.plot(*Q[dist.argmin()], "o", color="#1d3557", ms=3.5)
    a1.set_aspect("equal")
    a1.axis("off")
    a1.set_title(f"$k={k:g}$: the path touches all three sides", fontsize=8.5)
    us = np.linspace(0, 2 * math.pi, 3601)
    G = support_sum(P, k, us)
    assert G.min() > 1 - 1e-6
    a2.plot(np.degrees(us), G, color="#c1121f", lw=1)
    a2.axhline(1, color="#2d6a4f", lw=0.8, ls="--")
    a2.set_xlim(0, 360)
    a2.set_xticks([0, 90, 180, 270, 360])
    a2.set_xlabel("rotation $u$ (degrees)")
    a2.set_ylabel("$G(u)$")
    a2.set_title("support sum: $G\\geq1$ at every rotation", fontsize=8.5)
    fig.tight_layout(pad=0.3)
    fig.savefig(os.path.join(HERE, "fig_support.pdf"))
    plt.close(fig)


if __name__ == "__main__":
    PS = paths()
    s = svg(PS)
    open(os.path.join(HERE, "..", "visual.svg"), "w").write(s)
    figures(PS)
    print("visual.svg, fig_paths.pdf, fig_support.pdf written")
