#!/usr/bin/env python3
"""Header picture visual.svg: the room R with its five-letter colouring, P, Q and the six passable wall points.

Reads the room and colouring from the TeX source through verify_room22.Note and writes ../visual.svg.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("room", HERE / "verify_room22.py")
assert spec and spec.loader
_mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(_mod)
room = _mod.Note((HERE.parent / "paper" / "simple-22gon-invisible-points.tex").read_text())

FILL = {"A": "#c6dbef", "B": "#9ecae1", "C": "#e6e6e6", "D": "#fdd0a2", "E": "#fdae6b"}
U = 60  # pixels per unit
X0, Y0 = -4, 6  # top-left in room coordinates


def px(x: float, y: float) -> tuple[float, float]:
    return (x - X0) * U, (Y0 - y) * U


def main() -> None:
    out: list[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {8 * U} {8 * U}" '
        'font-family="Georgia, serif">',
        f'<rect width="{8 * U}" height="{8 * U}" fill="white"/>',
    ]
    for (x, y), c in sorted(room.colour.items()):
        sx, sy = px(x, y + 1)
        out.append(
            f'<rect x="{sx}" y="{sy}" width="{U}" height="{U}" fill="{FILL[c]}"/>'
        )
        cx, cy = px(x + 0.5, y + 0.5)
        out.append(
            f'<text x="{cx}" y="{cy + 7}" font-size="20" text-anchor="middle" fill="#444">{c}</text>'
        )
    pts = " ".join(f"{px(x, y)[0]},{px(x, y)[1]}" for x, y in room.corners)
    out.append(
        f'<polygon points="{pts}" fill="none" stroke="#222" stroke-width="4" stroke-linejoin="miter"/>'
    )
    for p, cols in room.table.items():
        if p in (room.P, room.Q):
            continue
        sx, sy = px(*p)
        out.append(
            f'<circle cx="{sx}" cy="{sy}" r="6" fill="white" stroke="#222" stroke-width="2"/>'
        )
    for p, name in ((room.P, "P"), (room.Q, "Q")):
        sx, sy = px(*p)
        out.append(f'<circle cx="{sx}" cy="{sy}" r="8" fill="#b5532a"/>')
        out.append(
            f'<text x="{sx + 10}" y="{sy - 9}" font-size="22" font-style="italic" fill="#b5532a" '
            f'stroke="white" stroke-width="5" paint-order="stroke">{name}</text>'
        )
    out.append("</svg>")
    target = HERE.parent / "visual.svg"
    target.write_text("\n".join(out) + "\n")
    print("wrote", target)


if __name__ == "__main__":
    sys.exit(main())
