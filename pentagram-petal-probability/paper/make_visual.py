"""Write ../visual.svg: a pentagram on five points of a circle, with three consecutive petals a, b, c shaded."""
from math import cos, pi, sin
from pathlib import Path

W, H, cx, cy, R = 780, 400, 200, 200, 165
INK, RUST, BLUE, GOLD, MUTED = "#284c69", "#99462d", "#5b84a8", "#c27a5e", "#6b6b6b"
ang = [0.0, 1.30, 2.45, 3.70, 5.05]  # five points, counterclockwise
P = [(cx + R * cos(t - pi / 2), cy - R * sin(t - pi / 2)) for t in ang]


def meet(p, q, r, s):
    """Intersection of lines pq and rs."""
    d = (q[0] - p[0]) * (s[1] - r[1]) - (q[1] - p[1]) * (s[0] - r[0])
    t = ((r[0] - p[0]) * (s[1] - r[1]) - (r[1] - p[1]) * (s[0] - r[0])) / d
    return p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])


def petal(k):
    """Petal at P_k: P_k and the two crossings on the chord P_{k+1} P_{k-1}."""
    a, b, c, d, e = (P[(k + i) % 5] for i in range(5))
    return a, meet(a, c, b, e), meet(a, d, b, e)


o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
     f'<rect width="{W}" height="{H}" fill="#fbfaf7"/>',
     f'<circle cx="{cx}" cy="{cy}" r="{R}" fill="none" stroke="{MUTED}" stroke-opacity="0.35"/>']
for k, (col, lab) in enumerate(((RUST, "a"), (BLUE, "b"), (GOLD, "c"))):
    tri = petal(k)
    o.append('<polygon points="' + " ".join(f"{x:.1f},{y:.1f}" for x, y in tri) + f'" fill="{col}" fill-opacity="0.35"/>')
    gx, gy = sum(x for x, _ in tri) / 3, sum(y for _, y in tri) / 3
    o.append(f'<text x="{gx:.1f}" y="{gy + 6:.1f}" font-family="Georgia, serif" font-style="italic" font-size="19" '
             f'fill="{col}" text-anchor="middle">{lab}</text>')
for i in range(5):
    p, q = P[i], P[(i + 2) % 5]
    o.append(f'<line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" stroke="{INK}" stroke-width="2"/>')
for x, y in P:
    o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4.5" fill="{INK}"/>')
lines = [("five uniform random points on a circle,", 19, INK),
         ("three consecutive petals a, b, c:", 19, INK),
         ("is P(a² &lt; bc) exactly 1/2?", 19, INK),
         ("no: certified by interval arithmetic,", 19, RUST),
         ("0.49994616 &lt; P &lt; 0.49994635", 23, INK)]
y = 105
for s_, size, col in lines:
    y += 48 if size > 19 else 32
    o.append(f'<text x="405" y="{y}" font-family="Georgia, serif" font-size="{size}" fill="{col}">{s_}</text>')
o.append("</svg>")
Path(__file__).resolve().parent.parent.joinpath("visual.svg").write_text("\n".join(o) + "\n")
