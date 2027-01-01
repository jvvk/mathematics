"""Figure 1: number of representations N = a^2 + 2p (a odd, p prime) for N = 3 mod 8, N <= 100,000."""
import math
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt

L: int = 100_000
sieve = bytearray([1]) * (L // 2 + 1)
sieve[0] = sieve[1] = 0
for i in range(2, math.isqrt(L // 2) + 1):
    if sieve[i]:
        sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
Ns = list(range(3, L + 1, 8))
reps = [sum(1 for a in range(1, math.isqrt(N) + 1, 2) if a * a < N and sieve[(N - a * a) // 2]) for N in Ns]
zeros = [N for N, r in zip(Ns, reps) if r == 0]
assert zeros == [3], zeros
print("zeros", zeros, "min for N > 3:", min(r for N, r in zip(Ns, reps) if N > 3), "max:", max(reps))

plt.rcParams.update({"font.family": "serif", "font.size": 9})
fig, ax = plt.subplots(figsize=(5.6, 2.4))
ax.scatter(Ns[1:], reps[1:], s=0.6, color="#284c69", alpha=0.35, linewidths=0, rasterized=True)
ax.scatter([3], [0], s=14, color="#99462d", zorder=3)
ax.annotate("$N=3$", (3, 0), xytext=(4000, 12), color="#99462d", fontsize=8)
ax.set_xlim(0, L)
ax.set_ylim(bottom=-3)
ax.set_xlabel("$N$")
ax.set_ylabel("representations")
ax.spines[["top", "right"]].set_visible(False)
fig.tight_layout()
fig.savefig("reps.pdf", dpi=300)
