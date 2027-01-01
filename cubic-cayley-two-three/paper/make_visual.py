"""Draw visual.svg: Cay(A4,{a,b,b^-1}) (truncated tetrahedron) contracts to K4; a Hamilton cycle in each."""
from math import hypot
from pathlib import Path

P = {1: (60, 200), 2: (240, 200), 3: (240, 20), 4: (60, 20)}
OFF = 48.0
def corner(i: int, j: int, base: dict, off: float) -> tuple[float, float]:
    (x, y), (u, v) = base[i], base[j]
    d = hypot(u - x, v - y)
    return (x + off * (u - x) / d, y + off * (v - y) / d)

def line(p, q, colour, width):
    return f'<line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" stroke="{colour}" stroke-width="{width}" stroke-linecap="round"/>'

out = ['<svg xmlns="http://www.w3.org/2000/svg" width="760" height="260" viewBox="0 0 760 260" font-family="Helvetica,Arial,sans-serif">',
       '<rect width="100%" height="100%" fill="white"/>', '<g transform="translate(40,20)">']
c = {(i, j): corner(i, j, P, OFF) for i in P for j in P if i != j}
for i in P:
    ks = [j for j in P if j != i]
    for a in range(3):
        for b in range(a + 1, 3):
            out.append(line(c[i, ks[a]], c[i, ks[b]], "#999", 1.2))
for i in P:
    for j in P:
        if i < j:
            out.append(line(c[i, j], c[j, i], "#999", 1.2))
cyc = [(1, 4), (1, 3), (1, 2), (2, 1), (2, 4), (2, 3), (3, 2), (3, 1), (3, 4), (4, 3), (4, 2), (4, 1)]
for k in range(len(cyc)):
    out.append(line(c[cyc[k]], c[cyc[(k + 1) % len(cyc)]], "#d1495b", 3.2))
for q in c.values():
    out.append(f'<circle cx="{q[0]:.1f}" cy="{q[1]:.1f}" r="3.6" fill="#222"/>')
out.append('<text x="150" y="232" font-size="14" text-anchor="middle" fill="#333">Cay(A₄, {a, b, b⁻¹})</text></g>')
out.append('<g><line x1="330" y1="130" x2="420" y2="130" stroke="#333" stroke-width="1.6"/><path d="M420,130 l-10,-5 v10 z" fill="#333"/>'
           '<text x="375" y="118" font-size="13" text-anchor="middle" fill="#333">contract triangles</text></g>')
out.append('<g transform="translate(440,20)">')
out.append(line(P[1], P[3], "#999", 1.2)); out.append(line(P[2], P[4], "#999", 1.2))
for a, b in [(1, 2), (2, 3), (3, 4), (4, 1)]:
    out.append(line(P[a], P[b], "#d1495b", 3.2))
for q in P.values():
    out.append(f'<circle cx="{q[0]}" cy="{q[1]}" r="5" fill="#222"/>')
out.append('<text x="150" y="232" font-size="14" text-anchor="middle" fill="#333">X = K₄</text></g></svg>')
Path(__file__).resolve().parents[1].joinpath("visual.svg").write_text("\n".join(out) + "\n")
