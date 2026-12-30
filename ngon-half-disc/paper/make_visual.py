"""Draw visual.svg: a random inscribed hexagon covering more than half the disc, and the certified
failure probability 1 - p_n (from verify/certificates/table.txt) against the leading term n / 2^(n-1).
Run from the release folder: python3 paper/make_visual.py"""

import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
rows = [
    l.split() for l in (ROOT / "verify/certificates/table.txt").read_text().splitlines()
]
q = {
    int(r[0]): 1 - (float(r[2]) + float(r[3])) / 2 for r in rows
}  # midpoint of the certified interval
q[4] = 1 - 0.126493723960229563

W, H = 780, 400
out = [
    f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" '
    'font-family="Helvetica,Arial,sans-serif">',
    f'<rect width="{W}" height="{H}" fill="#fbfaf7"/>',
]

# left: a circle with an inscribed hexagon (fixed angles, area > pi/2)
cx, cy, R = 175, 195, 140
ang = [0.15, 1.05, 2.0, 3.05, 4.1, 5.3]
area = 0.5 * sum(
    math.sin((ang[(i + 1) % 6] - ang[i]) % (2 * math.pi)) for i in range(6)
)
assert area > math.pi / 2
pts = " ".join(f"{cx + R * math.cos(a):.1f},{cy - R * math.sin(a):.1f}" for a in ang)
out.append(
    f'<circle cx="{cx}" cy="{cy}" r="{R}" fill="none" stroke="#1c1b1a" stroke-width="2"/>'
)
out.append(
    f'<polygon points="{pts}" fill="#2b5d8a" fill-opacity="0.25" stroke="#2b5d8a" stroke-width="2.5"/>'
)
for a in ang:
    out.append(
        f'<circle cx="{cx + R * math.cos(a):.1f}" cy="{cy - R * math.sin(a):.1f}" r="5" fill="#1c1b1a"/>'
    )
out.append(
    f'<text x="{cx}" y="370" font-size="15" text-anchor="middle" fill="#1c1b1a">area {area / math.pi:.2f} of the disc</text>'
)

# right: log10(1 - p_n) against n, with log10(n / 2^(n-1))
ox, oy, pw, ph = 420, 330, 320, 270
n0, n1, y0, y1 = 4, 25, -6.5, 0.0
X = lambda n: ox + (n - n0) / (n1 - n0) * pw
Y = lambda v: oy - (v - y0) / (y1 - y0) * ph
out.append(f'<line x1="{ox}" y1="{oy}" x2="{ox + pw}" y2="{oy}" stroke="#6b655c"/>')
out.append(f'<line x1="{ox}" y1="{oy}" x2="{ox}" y2="{oy - ph}" stroke="#6b655c"/>')
for n in (5, 10, 15, 20, 25):
    out.append(
        f'<text x="{X(n):.1f}" y="{oy + 20}" font-size="13" text-anchor="middle" fill="#6b655c">{n}</text>'
    )
for e in (0, -2, -4, -6):
    out.append(
        f'<text x="{ox - 8}" y="{Y(e) + 4:.1f}" font-size="13" text-anchor="end" fill="#6b655c">10<tspan dy="-6" font-size="10">{e}</tspan></text>'
    )
out.append(
    f'<text x="{ox + pw / 2}" y="{oy + 42}" font-size="14" text-anchor="middle" fill="#6b655c">number of points n</text>'
)
lead = " ".join(
    f"{X(n):.1f},{Y(math.log10(n / 2 ** (n - 1))):.1f}" for n in range(4, 26)
)
out.append(
    f'<polyline points="{lead}" fill="none" stroke="#c0592b" stroke-width="2" stroke-dasharray="6 4"/>'
)
for n in range(4, 26):
    out.append(
        f'<circle cx="{X(n):.1f}" cy="{Y(math.log10(q[n])):.1f}" r="4" fill="#2b5d8a"/>'
    )
out.append(f'<circle cx="{ox + 150}" cy="{oy - ph + 10}" r="4" fill="#2b5d8a"/>')
out.append(
    f'<text x="{ox + 160}" y="{oy - ph + 15}" font-size="14" fill="#1c1b1a">1 − p<tspan dy="4" font-size="10">n</tspan><tspan dy="-4">, certified</tspan></text>'
)
out.append(
    f'<line x1="{ox + 140}" y1="{oy - ph + 34}" x2="{ox + 158}" y2="{oy - ph + 34}" stroke="#c0592b" stroke-width="2" stroke-dasharray="6 4"/>'
)
out.append(
    f'<text x="{ox + 160}" y="{oy - ph + 39}" font-size="14" fill="#1c1b1a">n / 2<tspan dy="-6" font-size="10">n−1</tspan></text>'
)
out.append("</svg>")
(ROOT / "visual.svg").write_text("\n".join(out) + "\n")
print("wrote visual.svg")
