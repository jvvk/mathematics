"""Draw the 104 x 108 tiling by the 1,248 hole-free nonominoes (paper figure and README image).

Usage: python3 make_fig9.py [array] -> fig_tiling9.pdf, fig_tiling9.png
Pieces get one of five colours (DSatur order), so that no two touching pieces share one; piece edges are drawn dark.
"""
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection, PolyCollection

path = sys.argv[1] if len(sys.argv) > 1 else "../verify/tilings/9-104x108.txt"
g = [l.split() for l in open(path) if l.strip()]
H, W = len(g), len(g[0])
nbr: dict[str, set[str]] = {}
for i in range(H):
    for j in range(W):
        nbr.setdefault(g[i][j], set())
        for a, b in ((i + 1, j), (i, j + 1)):
            if a < H and b < W and g[a][b] != g[i][j]:
                nbr[g[i][j]].add(g[a][b]); nbr.setdefault(g[a][b], set()).add(g[i][j])
palette = ["#e2ebf3", "#b9cde0", "#8fb0cc", "#f0d9cf", "#d9a58f"]
col: dict[str, int] = {}
while len(col) < len(nbr):                             # DSatur: most-constrained uncoloured piece next
    lab = max((k for k in nbr if k not in col), key=lambda k: (len({col[m] for m in nbr[k] if m in col}), len(nbr[k])))
    used = {col[m] for m in nbr[lab] if m in col}
    free = [c for c in range(len(palette)) if c not in used]
    col[lab] = min(free, key=lambda c: (sum(1 for v in col.values() if v == c), c))   # least-used allowed colour

polys, colours = [], []
for i in range(H):                                     # horizontal runs of one piece, one rectangle each
    j = 0
    while j < W:
        k = j
        while k + 1 < W and g[i][k + 1] == g[i][j]: k += 1
        polys.append([(j, H - i), (k + 1, H - i), (k + 1, H - i - 1), (j, H - i - 1)])
        colours.append(palette[col[g[i][j]]]); j = k + 1
segs = []
for i in range(H + 1):                                 # horizontal edges between different pieces (or the border)
    j = 0
    while j < W:
        diff = lambda jj: i == 0 or i == H or g[i - 1][jj] != g[i][jj]
        if diff(j):
            k = j
            while k + 1 < W and diff(k + 1): k += 1
            segs.append([(j, H - i), (k + 1, H - i)]); j = k + 1
        else: j += 1
for j in range(W + 1):                                 # vertical edges
    i = 0
    while i < H:
        diff = lambda ii: j == 0 or j == W or g[ii][j - 1] != g[ii][j]
        if diff(i):
            k = i
            while k + 1 < H and diff(k + 1): k += 1
            segs.append([(j, H - i), (j, H - k - 1)]); i = k + 1
        else: i += 1

fig = plt.figure(figsize=(W / 16, H / 16))
ax = fig.add_axes([0, 0, 1, 1]); ax.set_xlim(-0.5, W + 0.5); ax.set_ylim(-0.5, H + 0.5); ax.set_aspect("equal"); ax.axis("off")
ax.add_collection(PolyCollection(polys, facecolors=colours, edgecolors="none", antialiased=False))
ax.add_collection(LineCollection(segs, colors="#284c69", linewidths=0.45, capstyle="projecting"))
fig.savefig("fig_tiling9.pdf"); fig.savefig("fig_tiling9.png", dpi=110)
print(f"{H} x {W}, {len(nbr)} pieces, {len(set(col.values()))} colours, {len(polys)} runs, {len(segs)} edges")
