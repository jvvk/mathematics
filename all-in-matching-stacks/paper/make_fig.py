"""Figure: the certified 2-faces in the (x, log2 z) plane, coloured by the depth N that closed them."""
import gzip, math
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import PolyCollection
from fractions import Fraction as F
polys, depth = [], []
for line in gzip.open("../verify/faces.txt.gz", "rt"):
    d, vs, N, m = line.strip().split(";")
    if d != "2": continue
    P = [tuple(F(t) for t in v.split(",")) for v in vs.split()]
    pts = []
    for i in range(len(P)):  # subdivide edges: straight in (x, z) is curved in (x, log2 z)
        (x0, z0), (x1, z1) = P[i], P[(i + 1) % len(P)]
        K = max(24, int(abs(math.log2(float(z1) / float(z0))) * 60))
        for k in range(K):
            t = k / K; pts.append((float(x0 + (x1 - x0) * t), math.log2(float(z0 + (z1 - z0) * t))))
    polys.append(pts); depth.append(int(N))
cols = {6: "#c6dbef", 8: "#6baed6", 10: "#2171b5", 12: "#08306b", 13: "#d94801"}
fig, (ax, bx) = plt.subplots(1, 2, figsize=(7.2, 3.4))
for a in (ax, bx):
    a.add_collection(PolyCollection(polys, facecolors=[cols[n] for n in depth], edgecolors="white", linewidths=0.08))
    a.set_xlabel("$x$  (with $y = 1$)"); a.set_ylabel(r"$\log_2 z$")
ax.set_xlim(0, 1); ax.set_ylim(-14, 5); ax.set_title("whole middle range", fontsize=9)
bx.set_xlim(0.96, 1); bx.set_ylim(-8, 0); bx.set_title("near the diagonal $x = y$", fontsize=9)
for n, c in cols.items(): ax.plot([], [], "s", color=c, label=f"depth {n}")
ax.legend(loc="upper left", fontsize=6.5, frameon=True, ncol=2)
fig.tight_layout(); fig.savefig("cells.png", dpi=300)
print(len(polys), "polygons")
