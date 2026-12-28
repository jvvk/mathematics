"""Share of 5-cell animals (rank two, asymptotic) that tile by translations alone: some linear form mod 5 on the difference lattice is
injective on the cells (Rao-Xue 2006 Thm 1.3 / Szegedy 1998). Uniform ordered 5-tuples of F_5^2 whose differences span."""
from fractions import Fraction
from itertools import product
P = list(product(range(5), repeat=2)); FORMS = [(1, t) for t in range(5)]+[(0, 1)]
val = [[(f[0]*p[0]+f[1]*p[1]) % 5 for f in FORMS] for p in P]
# state: per form, bitmask of labels used (or -1 once a label repeats); plus the span of the points seen (0, a line index, or 'all')
from collections import Counter
line = {p: next((i for i, f in enumerate(FORMS) if (f[0]*p[0]+f[1]*p[1]) % 5 == 0), None) for p in P if p != (0, 0)}
st = Counter({((1,)*6, 0): 1})                                   # first cell at the origin
for _ in range(4):
    nx: Counter = Counter()
    for (m, sp), c in st.items():
        for k, p in enumerate(P):
            q = tuple(-1 if x < 0 or x >> v & 1 else x | 1 << v for x, v in zip(m, val[k]))
            s = sp if p == (0, 0) or sp == 'all' else (line[p]+1 if sp in (0, line[p]+1) else 'all')
            nx[q, s] += c
    st = nx
tot = sum(c for (m, s), c in st.items() if s == 'all'); good = sum(c for (m, s), c in st.items() if s == 'all' and max(m) >= 0)
assert tot == (5**4-1)*(5**4-5)
assert Fraction(good, tot) == Fraction(171, 806)
print("translations alone:", Fraction(good, tot), good/tot)
