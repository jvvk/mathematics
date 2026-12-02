"""Is there a Bruhat-monotone coupling of the (a,b) class onto the n-cycles?

    python3 -I bruhat_flow.py 4 5 6 7     # every two-row (a, b) (and the hook (n-1, 1) as a control) for each n

For TP_2 A, w(s) = prod a_{i s(i)} is Bruhat-antitone (a cover s < s t swaps a non-inversion for an inversion,
and the 2x2 minor gives w(s t) <= w(s)). The class sizes satisfy ab |C_(a,b)| = n |C_(n)| = n!. So if a flow
sends mass ab from every tau of type (a,b) to n-cycles sigma with tau <= sigma (Bruhat), each n-cycle receiving
exactly n, then ab S_(a,b)(A) >= n C_n(A) for every Bruhat-antitone weight, in particular every TP_2 matrix.
Max flow (integer capacities) decides it; the deficit is reported if it fails.
"""

from __future__ import annotations

import itertools
import math
import sys
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

sys.path.insert(0, str(Path(__file__).resolve().parent))
from immanant import cycle_type


def rank_arrays(perms: np.ndarray) -> np.ndarray:
    """r[s, i, j] = #{k <= i : s(k) >= j}; tau <= sigma in Bruhat iff r_tau <= r_sigma entrywise."""
    n = perms.shape[1]
    ind = (perms[:, :, None] >= np.arange(n)[None, None, :]).astype(np.int16)
    return np.cumsum(ind, axis=1).reshape(len(perms), -1)


def check(n: int, typ: tuple[int, ...]) -> tuple[int, int]:
    allp = list(itertools.permutations(range(n)))
    T = np.array([p for p in allp if cycle_type(p) == typ])
    C = np.array([p for p in allp if cycle_type(p) == (n,)])
    rT, rC = rank_arrays(T), rank_arrays(C)
    # masses proportional to 1/|class|: |T| * mT = |C| * mC, use integers mT = |C|/g, mC = |T|/g
    g = math.gcd(len(T), len(C))
    mT, mC = len(C) // g, len(T) // g
    rows, cols = [], []
    for a in range(0, len(T), 256):
        le = (rT[a : a + 256, None, :] <= rC[None, :, :]).all(axis=2)
        ti, ci = np.nonzero(le)
        rows.append(ti + a)
        cols.append(ci)
    ti, ci = np.concatenate(rows), np.concatenate(cols)
    nT, nC = len(T), len(C)
    src, snk = 0, 1 + nT + nC
    big = mT * nT
    r = np.concatenate([np.zeros(nT, int), 1 + ti, 1 + nT + np.arange(nC)])
    c = np.concatenate([1 + np.arange(nT), 1 + nT + ci, np.full(nC, snk)])
    cap = np.concatenate([np.full(nT, mT), np.full(len(ti), big), np.full(nC, mC)])
    G = csr_matrix((cap.astype(np.int32), (r, c)), shape=(snk + 1, snk + 1))
    f = maximum_flow(G, src, snk).flow_value
    return f, mT * nT


if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        shapes = [(n - b, b) for b in range(1, n // 2 + 1)]
        for typ in shapes:
            f, need = check(n, typ)
            print(f"n={n} type={typ}: flow {f}/{need} {'COUPLING EXISTS' if f == need else 'FAILS'}", flush=True)
