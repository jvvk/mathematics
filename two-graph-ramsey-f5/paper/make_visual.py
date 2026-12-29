"""Write ../visual.svg: the 23 points of F_23 on a circle, infinity in the middle, and the four base triples {0, 1, r}."""
from math import cos, pi, sin
from pathlib import Path

W, H, cx, cy, R = 780, 400, 220, 200, 160
INK, RUST, BLUE, MUTED = "#284c69", "#99462d", "#5b84a8", "#6b6b6b"
pt = lambda i: (cx + R * sin(2 * pi * i / 23), cy - R * cos(2 * pi * i / 23))
o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
     f'<rect width="{W}" height="{H}" fill="#fbfaf7"/>',
     f'<circle cx="{cx}" cy="{cy}" r="{R}" fill="none" stroke="{MUTED}" stroke-opacity="0.25"/>']
for r, c in ((2, INK), (3, RUST), (5, BLUE), (13, "#c27a5e")):
    a, b, d = pt(0), pt(1), pt(r)
    o.append(f'<polygon points="{a[0]:.1f},{a[1]:.1f} {b[0]:.1f},{b[1]:.1f} {d[0]:.1f},{d[1]:.1f}" fill="{c}" '
             f'fill-opacity="0.13" stroke="{c}" stroke-width="2.2" stroke-linejoin="round"/>')
for i in range(23):
    x, y = pt(i); lx, ly = cx + (R + 17) * sin(2 * pi * i / 23), cy - (R + 17) * cos(2 * pi * i / 23)
    o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4" fill="{INK}"/>')
    o.append(f'<text x="{lx:.1f}" y="{ly + 4:.1f}" font-family="Helvetica, Arial, sans-serif" font-size="12" '
             f'fill="{INK}" text-anchor="middle">{i}</text>')
o.append(f'<circle cx="{cx}" cy="{cy}" r="5" fill="{RUST}"/><text x="{cx}" y="{cy + 22}" font-family="Georgia, serif" '
         f'font-size="18" fill="{RUST}" text-anchor="middle">∞</text>')
lines = [("triples {0, 1, r} for r = 2, 3, 5, 13", 19, INK),
         ("and all their images z ↦ az + b", 19, INK),
         ("with a a nonzero square mod 23:", 19, INK),
         ("1,012 triples on 24 points,", 19, INK),
         ("and no nice five-set", 19, RUST),
         ("so 25 ≤ f(5) ≤ 29", 26, INK)]
y = 110
for s_, size, col in lines:
    y += 46 if size > 19 else 30
    o.append(f'<text x="420" y="{y}" font-family="Georgia, serif" font-size="{size}" fill="{col}">{s_}</text>')
o.append("</svg>")
Path(__file__).resolve().parent.parent.joinpath("visual.svg").write_text("\n".join(o) + "\n")
