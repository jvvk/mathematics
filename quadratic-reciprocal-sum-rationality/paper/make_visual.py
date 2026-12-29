"""Write ../visual.svg: which cases of sum 1/(an^2+bn+c) are settled, by the sign of D and whether a divides b."""
from pathlib import Path

W, H = 780, 330
INK, MUTED, BG = "#284c69", "#6b6b6b", "#fbfaf7"
TR, RA, OP = "#dfe9f2", "#f0dccf", "#ececec"
cols = ["D &lt; 0", "D = 0", "D > 0, not a square", "D > 0, a square"]
rows = [("a | b", [("transcendental", TR), ("transcendental", TR), ("transcendental", TR, True), None]),
        ("a ∤ b", [("open", OP), ("open", OP), ("open", OP), None])]
x0, y0, cw, rh = 120, 70, 165, 95
o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
     f'<rect width="{W}" height="{H}" fill="{BG}"/>']
t = lambda x, y, s, size=16, col=INK, w="400", fam="Helvetica, Arial, sans-serif": \
    f'<text x="{x}" y="{y}" font-family="{fam}" font-size="{size}" font-weight="{w}" fill="{col}" text-anchor="middle">{s}</text>'
for j, c in enumerate(cols):
    o.append(t(x0 + j * cw + cw / 2, y0 - 16, c, 15, MUTED))
for i, (lab, cells) in enumerate(rows):
    y = y0 + i * rh
    o.append(t(x0 - 50, y + rh / 2 + 6, lab, 18, INK, "600", "Georgia, serif"))
    for j, cell in enumerate(cells[:3]):
        text, fill = cell[0], cell[1]
        new = len(cell) > 2
        o.append(f'<rect x="{x0 + j * cw + 4}" y="{y + 4}" width="{cw - 8}" height="{rh - 8}" rx="8" fill="{fill}" '
                 f'stroke="{INK if new else "none"}" stroke-width="2.5"/>')
        o.append(t(x0 + j * cw + cw / 2, y + rh / 2 + (0 if new else 6), text, 16, INK if text != "open" else MUTED))
        if new: o.append(t(x0 + j * cw + cw / 2, y + rh / 2 + 22, "new: Schanuel", 13, INK, "600"))
# the square column spans both rows
xs = x0 + 3 * cw
o.append(f'<rect x="{xs + 4}" y="{y0 + 4}" width="{cw - 8}" height="{2 * rh - 8}" rx="8" fill="{RA}"/>')
o.append(t(xs + cw / 2, y0 + rh - 14, "rational exactly", 16))
o.append(t(xs + cw / 2, y0 + rh + 6, "when D = k²a²;", 16))
o.append(t(xs + cw / 2, y0 + rh + 26, "else transcendental", 16))
o.append(t(W / 2, H - 22, "S = Σ 1/(an² + bn + c), D = b² − 4ac · every settled case proved in Lean", 15, MUTED))
o.append("</svg>")
Path(__file__).resolve().parent.parent.joinpath("visual.svg").write_text("\n".join(o) + "\n")
