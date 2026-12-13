"""Writes ../visual.svg (README header): the 1/5 Poncelet family in the ellipse x^2/4 + y^2 = 1.
Uses the orbits computed and checked by poncelet.py. Run: python3 -I visual.py
"""
from __future__ import annotations

import math
from pathlib import Path

import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))  # run with -I: add this folder explicitly
import poncelet as P  # noqa: E402

W, H, S = 680, 380, 155.0  # canvas and scale (pixels per unit)


def xy(p: tuple[float, float]) -> str:
    return f"{W / 2 + S * p[0]:.1f},{H / 2 - S * p[1]:.1f}"


def main() -> None:
    eps = 1e-3
    orbits = []
    for t in [0.0] + [0.18 * k for k in range(1, 7)]:
        p = (P.A * math.cos(t), P.B * math.sin(t))
        nrm = math.atan2(p[1] / P.B**2, p[0] / P.A**2)
        orbits.append(P.pick(p, nrm + math.pi / 2 + eps, nrm + 3 * math.pi / 2 - eps, 1))
    for o in orbits:
        assert P.check(o) < P.TOL  # closure and full vector reflection law
    lam = [l for o in orbits for l in P.caustic(o)]
    assert max(lam) - min(lam) < 1e-9
    parts = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
             f'<rect width="{W}" height="{H}" fill="white"/>',
             f'<ellipse cx="{W/2}" cy="{H/2}" rx="{S*P.A}" ry="{S*P.B}" fill="none" stroke="#222" stroke-width="2"/>']
    for o in orbits[1:]:
        parts.append(f'<polygon points="{" ".join(xy(q) for q in o[:5])}" fill="none" stroke="#999" stroke-width="0.9"/>')
    parts.append(f'<polygon points="{" ".join(xy(q) for q in orbits[0][:5])}" fill="none" stroke="#bf5f00" stroke-width="2.4"/>')
    parts.append("</svg>")
    out = Path(__file__).resolve().parent.parent / "visual.svg"
    out.write_text("\n".join(parts) + "\n")
    print(f"wrote {out.name}: {len(orbits)} orbits, common caustic lambda = {lam[0]:.12f}")


if __name__ == "__main__":
    main()
