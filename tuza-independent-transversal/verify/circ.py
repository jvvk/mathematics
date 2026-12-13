"""Recompute Codex's circle2 table: base Cay(Z13,{±1,±5}), r full layers + one layer missing vertex 0; exact nu, tau."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leaf import opt_pack, opt_cover
n = 13
E = {tuple(sorted((i, (i + s) % n))) for i in range(n) for s in (1, 5)}
for r in (1, 2, 3, 4):
    layers = {s: set(range(n)) for s in range(r)}; layers[r] = set(range(1, n))
    nu = opt_pack(E, layers); tau = opt_cover(E, layers)[0]
    print(f"r={r} nu={nu} tau={tau} 2nu={2*nu}")
