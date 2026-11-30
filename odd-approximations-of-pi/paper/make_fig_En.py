"""Figure: E_n = lambda_n - n/4 for n <= 1000, computed from lambda_n = max_theta sum_k f(theta + k)."""
from pathlib import Path

import matplotlib
import numpy as np
from scipy.optimize import minimize_scalar

matplotlib.use("Agg")
import matplotlib.pyplot as plt

f = lambda x: np.maximum(np.cos(x), 0.0) ** 2
N, G = 1000, 40000
th = np.linspace(0, 2 * np.pi, G, endpoint=False)
S = np.zeros(G)
E = np.empty(N + 1); E[0] = 0
for n in range(1, N + 1):
    S += f(th + n)
    i = int(np.argmax(S))
    h = 2 * np.pi / G
    res = minimize_scalar(lambda t: -np.sum(f(t + np.arange(1, n + 1))), bounds=(th[i] - h, th[i] + h), method="bounded",
                          options={"xatol": 1e-13})
    E[n] = max(S[i], -res.fun) - n / 4
n_best = int(np.argmax(E))
print(f"max E_n for n<={N}: n={n_best}, E={E[n_best]:.7f}")
fig, ax = plt.subplots(figsize=(6.0, 2.6))
ax.plot(range(1, N + 1), E[1:], ".", ms=1.5, color="#9a9a9a")
ax.step(range(1, N + 1), np.maximum.accumulate(E[1:]), where="post", lw=1.4, color="#2563a8", label="running maximum")
ax.legend(frameon=False, fontsize=9, loc="upper left")
ax.axhline(2, color="#c0392b", lw=1, ls="--"); ax.text(N, 2.03, "conjectured bound $2$", ha="right", va="bottom", fontsize=9, color="#c0392b")
ax.plot(n_best, E[n_best], "o", color="#c0392b", ms=4)
ax.annotate(rf"$E_{{{n_best}}}\approx{E[n_best]:.4f}$", (n_best, E[n_best]), (-40, 10), textcoords="offset points", fontsize=9)
ax.set_xlabel("$n$"); ax.set_ylabel(r"$E_n=\lambda_n-n/4$"); ax.set_ylim(0, 2.3)
ax.spines[["top", "right"]].set_visible(False)
fig.tight_layout()
fig.savefig(Path(__file__).parent / "fig_En.pdf", bbox_inches="tight"); fig.savefig(Path(__file__).parent / "fig_En.png", dpi=170, bbox_inches="tight")
