"""Data for Figures 1-2 (exact rows by the first-return recurrence; plotted values are floats).
Fig 1: b_100(j)/max_j b_100(j). Fig 2: tilted laws b_100(j) e^{sj} / sum, for several s (both signs)."""
import math
from pathlib import Path
from flint import fmpz_poly

n = 100
B = [fmpz_poly([1])]
q = fmpz_poly([0, 1])
for k in range(1, n + 1):
    B.append(sum(((q ** i) * B[i] * B[k - 1 - i] for i in range(k)), fmpz_poly([0])))
b = [int(c) for c in B[n].coeffs()]
N = len(b) - 1
root = Path(__file__).resolve().parent.parent
# work tree: paper/verify/figdata.py -> paper/figdata; release tree: verify/figdata.py -> paper/figdata
out = root / "paper" / "figdata" if (root / "paper").is_dir() else root / "figdata"
out.mkdir(exist_ok=True)
m = max(b)
mode = b.index(m)
with open(out / "row100.dat", "w") as f:
    f.write("j y\n")
    for j in range(0, N + 1, 10):
        f.write(f"{j} {b[j] / m:.6g}\n")
logb = [math.log(x) for x in b]
for s in (-0.02, 0.0, 0.004, 0.012):
    w = [lb + s * j for j, lb in enumerate(logb)]
    mx = max(w)
    Z = sum(math.exp(x - mx) for x in w)
    with open(out / f"tilt_{s:+.3f}.dat", "w") as f:
        f.write("j y\n")
        for j in range(0, N + 1, 10):
            f.write(f"{j} {math.exp(w[j] - mx) / Z:.6g}\n")
    print("s", s, "peak at", max(range(N + 1), key=lambda j: w[j]))
print("N", N, "mode", mode, "mode/n^1.5", mode / n ** 1.5)
