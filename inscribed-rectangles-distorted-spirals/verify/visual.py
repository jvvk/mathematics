"""Header image for the release README: a close-up of Figure 1(b) as a standalone SVG (../visual.svg)."""

from __future__ import annotations

from pathlib import Path

import numpy as np

from figs import solve_square, spiral

OUT = Path(__file__).resolve().parent.parent / "visual.svg"
W, H, SC = 680, 420, 520.0
CX, CY = W / 2 - 0.06 * SC, H / 2


def xy(p: np.ndarray) -> tuple[float, float]:
    return CX + SC * p[0], CY - SC * p[1]


def main() -> None:
    times, _ = solve_square()
    t = np.linspace(11.0, 56.0, 4000)
    pts = " ".join("{:.1f},{:.1f}".format(*xy(p)) for p in spiral(t, 1.0))
    sq = [xy(p) for p in spiral(times, 1.0)]
    poly = " ".join(f"{x:.1f},{y:.1f}" for x, y in sq)
    dots = "".join(
        f'<circle cx="{x:.1f}" cy="{y:.1f}" r="3.2" fill="#b4541a"/>' for x, y in sq
    )
    lim = xy(np.array([0.0, 0.0]))
    svg = (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">'
        f'<rect width="{W}" height="{H}" fill="#ffffff"/>'
        f'<polyline points="{pts}" fill="none" stroke="#6b6b6b" stroke-width="0.6"/>'
        f'<polygon points="{poly}" fill="none" stroke="#b4541a" stroke-width="2.2"/>{dots}'
        f'<circle cx="{lim[0]:.1f}" cy="{lim[1]:.1f}" r="2" fill="#000"/>'
        "</svg>\n"
    )
    OUT.write_text(svg)
    print(
        f"wrote {OUT.name}: square on turns at t = "
        + ", ".join(f"{x:.2f}" for x in times)
    )


if __name__ == "__main__":
    main()
