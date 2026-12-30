"""Exact distribution of T for n = 1..4 (all 2^(n^2) matrices), using sortsim.T (October 2026, Claude)."""
import sys, collections
from fractions import Fraction
import numpy as np
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from sortsim import T
for n in (1, 2, 3, 4):
    c = collections.Counter()
    for bits in range(1 << (n * n)):
        A = np.array([(bits >> k) & 1 for k in range(n * n)], dtype=bool).reshape(n, n)
        c[T(A)] += 1
    print(n, tuple(c[t] for t in sorted(c)), "from T =", min(c), " mean", Fraction(sum(t * v for t, v in c.items()), 1 << (n * n)))
