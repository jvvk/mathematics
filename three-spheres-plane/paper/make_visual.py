"""Write ../visual.svg: three unit spheres on a line (side view), random points on each, and the right angle at P_B."""
from math import cos, pi, sin
from pathlib import Path

W, H, s = 780, 400, 80  # s pixels per unit
INK, RUST, BLUE, MUTED = "#284c69", "#99462d", "#5b84a8", "#6b6b6b"
ox, oy = 200, 205
X = lambda x, y: (ox + s * x, oy - s * y)
A, B, C = (-1, 0), (0, 0), (1, 0)
pa = (-1 + cos(2.2), sin(2.2)); pb = (cos(1.15), sin(1.15)); pc = (1 + cos(-0.6), sin(-0.6))
o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
     f'<rect width="{W}" height="{H}" fill="#fbfaf7"/>']
for c, col, wgt in ((A, MUTED, 1.4), (B, BLUE, 2.2), (C, MUTED, 1.4)):
    x, y = X(*c)
    o.append(f'<circle cx="{x}" cy="{y}" r="{s}" fill="none" stroke="{col}" stroke-width="{wgt}" stroke-opacity="0.7"/>')
(ax, ay), (cx_, cy_) = X(*A), X(*C)
o.append(f'<line x1="{ax}" y1="{ay}" x2="{cx_}" y2="{cy_}" stroke="{INK}" stroke-width="3"/>')
pts = [X(*pa), X(*pb), X(*pc)]
o.append('<polygon points="' + " ".join(f"{x:.1f},{y:.1f}" for x, y in pts) + f'" fill="{RUST}" fill-opacity="0.12" '
         f'stroke="{RUST}" stroke-width="2" stroke-linejoin="round"/>')
bx, by = pts[1]
for q in (A, C):
    qx, qy = X(*q)
    o.append(f'<line x1="{bx:.1f}" y1="{by:.1f}" x2="{qx}" y2="{qy}" stroke="{BLUE}" stroke-width="1.5" stroke-dasharray="5 4"/>')
for (x, y), lab in zip(pts, ("P_A", "P_B", "P_C")):
    o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="5" fill="{RUST}"/>')
    o.append(f'<text x="{x + 8:.1f}" y="{y - 8:.1f}" font-family="Georgia, serif" font-style="italic" font-size="16" '
             f'fill="{RUST}">{lab[0]}<tspan font-size="11" dy="4">{lab[2]}</tspan></text>')
for c, lab in ((A, "A"), (B, "B"), (C, "C")):
    x, y = X(*c)
    o.append(f'<circle cx="{x}" cy="{y}" r="3.5" fill="{INK}"/><text x="{x}" y="{y + 20}" font-family="Georgia, serif" '
             f'font-style="italic" font-size="16" fill="{INK}" text-anchor="middle">{lab}</text>')
lines = [("a random point on each sphere;", 19, INK),
         ("does their plane cut the segment AC?", 19, INK),
         ("P<tspan font-size=\"13\" dy=\"4\">B</tspan><tspan dy=\"-4\"> sees AC at a right angle,</tspan>", 19, BLUE),
         ("so one reflection swaps the answers:", 19, INK),
         ("probability exactly 1/2", 26, RUST)]
y = 100
for s_, size, col in lines:
    y += 48 if size > 19 else 32
    o.append(f'<text x="430" y="{y}" font-family="Georgia, serif" font-size="{size}" fill="{col}">{s_}</text>')
o.append("</svg>")
Path(__file__).resolve().parent.parent.joinpath("visual.svg").write_text("\n".join(o) + "\n")
