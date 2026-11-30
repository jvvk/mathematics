"""Figure: the small divisors of the odd Fourier modes of g. Plots m^3 b_m = 4m^2/(pi|m^2-4||sin(m/2)|) for odd m."""
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt

M = 1200
m = np.arange(3, M + 1, 2)
w = 4 * m**2 / (np.pi * np.abs(m**2 - 4) * np.abs(np.sin(m / 2)))
w710 = 4 * 710**2 / (np.pi * (710**2 - 4) * abs(np.sin(355)))  # what an odd mode at 710 would give
top = {int(k) for k in m[np.argsort(w)[-4:]]}
assert 333 in top, top
assert w710 > 100 * w.max()
print("max odd:", int(m[np.argmax(w)]), w.max(), " 710 if odd:", w710)
fig, ax = plt.subplots(figsize=(6.0, 2.7))
ax.vlines(m, 1, w, color="#9a9a9a", lw=0.6)
for k in (19, 25, 333):
    ax.plot(k, w[m == k][0], "o", color="#2563a8", ms=4)
ax.annotate("$m=19, 25$", (25, w[m == 25][0]), (6, 4), textcoords="offset points", fontsize=8, color="#2563a8")
ax.annotate("$m=333$", (333, w[m == 333][0]), (4, 3), textcoords="offset points", fontsize=8, color="#2563a8")
ax.plot(710, w710, "o", mfc="white", mec="#c0392b", ms=5)
ax.annotate("$m=710$ would be here,\nbut it is even and $\\hat f(710)=0$", (710, w710), (10, -4), textcoords="offset points",
            fontsize=8, color="#c0392b", va="top")
ax.set_yscale("log"); ax.set_ylim(1, 2e5); ax.set_xlim(0, M)
ax.set_xlabel("odd frequency $m$"); ax.set_ylabel("$m^3 b_m$")
ax.spines[["top", "right"]].set_visible(False)
fig.tight_layout()
fig.savefig(Path(__file__).parent / "fig_bm.pdf", bbox_inches="tight")
