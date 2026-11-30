"""Folder header visual: the small divisors m^3 b_m for odd m (only odd near-multiples of 2 pi matter)."""
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({"font.family": "DejaVu Sans", "svg.fonttype": "none"})
M = 1200
m = np.arange(3, M + 1, 2)
w = 4 * m**2 / (np.pi * np.abs(m**2 - 4) * np.abs(np.sin(m / 2)))
w710 = 4 * 710**2 / (np.pi * (710**2 - 4) * abs(np.sin(355)))
fig, ax = plt.subplots(figsize=(6.56, 3.94))
fig.patch.set_facecolor("white")
ax.vlines(m, 1, w, color="#9a9a9a", lw=0.6)
ax.plot(333, w[m == 333][0], "o", color="#2563a8", ms=5)
ax.annotate("333 is odd: a spike (333/106 ≈ π)", (333, w[m == 333][0]), (6, 4), textcoords="offset points",
            fontsize=9, color="#2563a8")
ax.plot(710, w710, "o", mfc="white", mec="#c0392b", ms=6)
ax.annotate("710 is even: a spike would sit here,\nbut that mode is zero (710/226 = 355/113 ≈ π)", (710, w710), (10, -4), textcoords="offset points",
            fontsize=9, color="#c0392b", va="top")
ax.set_yscale("log"); ax.set_ylim(1, 2e5); ax.set_xlim(0, M)
ax.set_xlabel("odd frequency m"); ax.set_ylabel("size of mode m (scaled by m³)")
ax.set_title("The constant is bounded exactly when the odd denominators of 1/(2π) are not too good",
             fontsize=10, loc="left")
ax.spines[["top", "right"]].set_visible(False)
fig.tight_layout()
fig.savefig(Path(__file__).parent.parent / "visual.svg", facecolor="white")
