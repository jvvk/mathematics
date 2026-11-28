"""Stanley, Additional problems for EC1 (25 Nov 2026), Problem 1.23(b): a combinatorial proof of
    sum_{t at height n of the factorial tree} omega(t) = g_n(q).

Left side as objects. A vertex at height n is a sequence j = (j_1, ..., j_n), j_m in {0, ..., m-1} (child i of a vertex
at height m-1 is j_m = m - i). Its label is a_n(j) with a_0 = 1, a_m = a_{m-1} + q a_{j_m}. Expanding, a_n(j) is the
sum over down-paths P from n to 0 (at a current vertex m >= 1 either STEP to m-1, weight 1, or JUMP to j_m, weight q)
of q^{#jumps}. So the left side is the weighted count of pairs (j, P).

Right side as objects: digraphs G on [n] whose components are directed cycles or directed paths (succ = partial
injection), weight q^{#path components}.

Bijection Theta_n(j, P), recursive in n (no generating functions):
 * P STEPS at n: build H = Theta_{n-1}(j_1..j_{n-1}, P) on [n-1]; insert n using the free value j_n:
       j_n = 0       -> n becomes a loop (a 1-cycle);
       j_n = x >= 1  -> n is inserted right after x (x -> n -> old succ(x), or n becomes the new end if x was an end).
   Inverse: n is not the start of a path; remove it by splicing.
 * P JUMPS at n to j (weight q): the values j_{j+1}, ..., j_{n-1} are not read by P; decode them as an ordered list
   x_1, ..., x_r (r = n-1-j) of distinct elements of [n-1]: j_{n-1} picks x_1 among n-1 elements (by rank), j_{n-2}
   picks x_2 among the remaining n-2, ..., j_{j+1} picks x_r among the remaining j+1. Put the path n -> x_1 -> ... -> x_r
   and place H = Theta_j(j_1..j_j, P from j) on the j unused elements of [n-1], order-preservingly relabelled.
   Inverse: n is the start of a path.
"""

from __future__ import annotations

import itertools
import sys
from collections import Counter


def objects(n):
    """All pairs (j, moves) with moves the list of 'S'/'J' choices of the down-path from n to 0."""
    for j in itertools.product(*[range(m) for m in range(1, n + 1)]):

        def paths(m):
            if m == 0:
                yield ()
                return
            for rest in paths(m - 1):
                yield ("S",) + rest
            for rest in paths(j[m - 1]):
                yield ("J",) + rest

        for P in paths(n):
            yield j, P


def theta(n, j, P):
    """Return succ as a dict on [1..n] (missing key = path end)."""
    if n == 0:
        return {}
    move, rest = P[0], P[1:]
    if move == "S":
        H = theta(n - 1, j[: n - 1], rest)
        x = j[n - 1]
        if x == 0:
            H[n] = n
        else:
            if x in H:
                H[n] = H[x]
            H[x] = n
        return H
    jj = j[n - 1]  # jump target
    pool = list(range(1, n))
    xs = []
    for m in range(n - 1, jj, -1):  # j_{n-1} picks x_1, ..., j_{jj+1} picks x_r
        xs.append(pool.pop(j[m - 1]))
    Hs = theta(jj, j[:jj], rest)
    rel = {
        k + 1: v for k, v in enumerate(pool)
    }  # order-preserving relabel [jj] -> unused elements
    G = {rel[a]: rel[b] for a, b in Hs.items()}
    chain = [n] + xs
    for a, b in zip(chain, chain[1:]):
        G[a] = b
    return G


def n_paths(G, n):
    targets = set(G.values())
    return sum(
        1 for v in range(1, n + 1) if v not in targets
    )  # path starts = in-degree 0


def all_structures(n):
    """All partial injections on [n] (paths + cycles), as frozen succ dicts."""
    out = []
    for k in range(n + 1):
        for dom in itertools.combinations(range(1, n + 1), k):
            for img in itertools.permutations(range(1, n + 1), k):
                out.append(frozenset(zip(dom, img)))
    return out


def check(nmax):
    for n in range(1, nmax + 1):
        imgs = Counter()
        weight_ok = True
        for j, P in objects(n):
            G = theta(n, j, P)
            jumps = P.count("J")
            if n_paths(G, n) != jumps:
                weight_ok = False
            imgs[frozenset(G.items())] += 1
        S = all_structures(n)
        assert weight_ok, f"weight not preserved at n={n}"
        assert all(c == 1 for c in imgs.values()), f"not injective at n={n}"
        assert set(imgs) == set(S), f"not onto at n={n}"
        poly = Counter(n_paths(dict(G), n) for G in S)
        print(
            f"n={n}: {len(S)} objects <-> {len(S)} path/cycle digraphs; #jumps = #paths; g_n(q) coeffs {dict(sorted(poly.items()))}"
        )


if __name__ == "__main__":
    if not __debug__:
        sys.exit("refusing to run under python -O: the checks are assertions")
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
