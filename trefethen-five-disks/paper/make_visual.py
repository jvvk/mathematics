"""Write ../visual.svg: five unit disks placed inside a disk of radius 3 (one terminal configuration)."""
from math import cos, hypot, pi, radians, sin
from pathlib import Path

W, H, s = 780, 400, 55
INK, RUST, BLUE, MUTED = "#284c69", "#99462d", "#5b84a8", "#6b6b6b"
cx, cy = 200, 200
cen = [(2.0, 0), (2.0, 75), (1.9, 150), (2.0, 220), (2.0, 290)]
P = [(r * cos(radians(t)), r * sin(radians(t))) for r, t in cen]
assert all(hypot(p[0] - q[0], p[1] - q[1]) >= 2 for i, p in enumerate(P) for q in P[i + 1:])
assert all(hypot(*p) <= 2 for p in P)
o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
     f'<rect width="{W}" height="{H}" fill="#fbfaf7"/>',
     f'<circle cx="{cx}" cy="{cy}" r="{3 * s}" fill="none" stroke="{INK}" stroke-width="2.5"/>']
for k, (x, y) in enumerate(P):
    col = RUST if k < 3 else BLUE
    o.append(f'<circle cx="{cx + s * x:.1f}" cy="{cy - s * y:.1f}" r="{s}" fill="{col}" fill-opacity="0.18" '
             f'stroke="{col}" stroke-width="2"/>')
    o.append(f'<text x="{cx + s * x:.1f}" y="{cy - s * y + 6:.1f}" font-family="Georgia, serif" font-size="17" '
             f'fill="{col}" text-anchor="middle">{k + 1}</text>')
lines = [("unit disks dropped uniformly at random", 19, INK),
         ("into a disk of radius 3 until none fits:", 19, INK),
         ("the chance that exactly five fit is", 19, INK),
         ("0.053156456539...", 26, RUST),
         ("twelve decimals, certified", 19, BLUE)]
y = 100
for s_, size, col in lines:
    y += 48 if size > 19 else 32
    o.append(f'<text x="400" y="{y}" font-family="Georgia, serif" font-size="{size}" fill="{col}">{s_}</text>')
o.append("</svg>")
Path(__file__).resolve().parent.parent.joinpath("visual.svg").write_text("\n".join(o) + "\n")
