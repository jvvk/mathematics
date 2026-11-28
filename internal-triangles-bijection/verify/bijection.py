"""Stanley, Catalan Numbers, Problem A5(b): a direct bijection for t(n) = 2*binom(2n-3, n-4).

Objects. Binary trees with n nodes (None = empty, (left, right) = node). Under the standard triangulation <-> binary
tree bijection, internal triangles of a triangulation of the (n+2)-gon are exactly the non-root nodes with two
children. Mirroring the whole tree swaps "v is a left child" and "v is a right child", so it suffices to biject

    A_n = {(T, v): v a RIGHT child in T with both children nonempty}
    B_n = {words with n-4 letters U and n+1 letters D}.

Map phi: A_n -> B_n. Let p be the parent of v, and s_1, ..., s_k = p the spine from the root to p.
 * Each spine node s_i (i < k) goes left or right to s_{i+1}; let S_i be its other subtree.
   Spine node going LEFT  -> excursion  U dyck(S_i) D        (above the axis)
   Spine node going RIGHT -> excursion  D bar(dyck(S_i)) U   (below the axis)
   The concatenation B is a bridge (balanced word); its excursions recover the spine.
 * Five trees remain: T1 = p.left, v.left = (L1, L2), v.right = (R1, R2).
   phi(T, v) = B + D bar(dyck(T1)) + D bar(dyck(L1)) + D bar(dyck(L2)) + D bar(dyck(R1)) + D bar(dyck(R2)).
 dyck(): standard binary tree -> Dyck word, dyck(None) = "", dyck((l, r)) = U dyck(l) D dyck(r). bar() swaps U, D.
Inverse: B = prefix up to the LAST visit to level 0; after it the word is D E1 D E2 ... D E5 with E_j the segment from
the first arrival at level -j to the last visit of level -j (a reflected Dyck word).
"""

from __future__ import annotations

import sys
from functools import lru_cache
from math import comb

Tree = object  # None or (Tree, Tree)


@lru_cache(None)
def trees(n: int) -> tuple:
    if n == 0:
        return (None,)
    out = []
    for k in range(n):
        for l in trees(k):
            for r in trees(n - 1 - k):
                out.append((l, r))
    return tuple(out)


def size(t) -> int:
    return 0 if t is None else 1 + size(t[0]) + size(t[1])


def dyck(t) -> str:
    return "" if t is None else "U" + dyck(t[0]) + "D" + dyck(t[1])


def undyck(w: str):
    """Inverse of dyck on Dyck words."""
    if not w:
        return None
    h, i = 0, 0
    for i, c in enumerate(w):
        h += 1 if c == "U" else -1
        if h == 0:
            break
    return (undyck(w[1:i]), undyck(w[i + 1 :]))


def bar(w: str) -> str:
    return w.translate(str.maketrans("UD", "DU"))


def marked_pairs(n: int):
    """All (T, path) with path = tuple of 'L'/'R' from root to v, v a right child with two children."""

    def walk(t, path):
        if t is None:
            return
        yield path, t
        yield from walk(t[0], path + ("L",))
        yield from walk(t[1], path + ("R",))

    for T in trees(n):
        for path, node in walk(T, ()):
            if path and path[-1] == "R" and node[0] is not None and node[1] is not None:
                yield T, path


def phi(T, path) -> str:
    B, node = [], T
    for step in path[:-1]:  # spine nodes s_1..s_{k-1}, then node = p
        if step == "L":
            B.append("U" + dyck(node[1]) + "D")
            node = node[0]
        else:
            B.append("D" + bar(dyck(node[0])) + "U")
            node = node[1]
    p = node
    v = p[1]
    T1, (L1, L2), (R1, R2) = p[0], v[0], v[1]
    return "".join(B) + "".join("D" + bar(dyck(x)) for x in (T1, L1, L2, R1, R2))


def psi(w: str):
    """Inverse of phi."""
    h, levels = 0, [0]
    for c in w:
        h += 1 if c == "U" else -1
        levels.append(h)
    last0 = max(i for i, x in enumerate(levels) if x == 0)
    B, rest = w[:last0], w[last0:]
    # split rest = D E1 D E2 ... D E5 using last visits to -1..-5 (levels relative to start of rest)
    parts, h, start = [], 0, 0
    lv = [0]
    for c in rest:
        h += 1 if c == "U" else -1
        lv.append(h)
    bounds = [max(i for i, x in enumerate(lv) if x == -j) for j in range(1, 6)]
    # E_1 starts after the first D; E_{j+1} starts after the D that follows the last visit to level -j
    start = 1
    for j in range(5):
        parts.append(rest[start:bounds[j]])
        start = bounds[j] + 1
    T1, L1, L2, R1, R2 = (undyck(bar(x)) for x in parts)
    # decode the bridge B into spine steps
    steps, i = [], 0
    while i < len(B):
        h, j = 0, i
        while True:
            h += 1 if B[j] == "U" else -1
            j += 1
            if h == 0:
                break
        exc = B[i:j]
        if exc[0] == "U":
            steps.append(("L", undyck(exc[1:-1])))
        else:
            steps.append(("R", undyck(bar(exc[1:-1]))))
        i = j
    sub = (T1, (((L1, L2)), (R1, R2)))
    # p = (T1, v), v = ((L1,L2) node, (R1,R2) node)
    p = (T1, ((L1, L2), (R1, R2)))
    node = p
    for d, S in reversed(steps):
        node = (node, S) if d == "L" else (S, node)
    path = tuple(d for d, _ in steps) + ("R",)
    del sub
    return node, path


def check(nmax: int) -> None:
    for n in range(4, nmax + 1):
        A = list(marked_pairs(n))
        images = [phi(T, p) for T, p in A]
        target = comb(2 * n - 3, n - 4)
        assert len(A) == target, (n, len(A), target)
        assert len(set(images)) == len(images), f"phi not injective at n={n}"
        assert all(w.count("U") == n - 4 and w.count("D") == n + 1 for w in images), n
        assert all(psi(w) == (T, p) for w, (T, p) in zip(images, A)), (
            f"psi o phi != id at n={n}"
        )
        total_internal = 2 * len(A)
        assert total_internal == 2 * comb(2 * n - 3, n - 4)
        print(
            f"n={n}: |A_n| = {len(A)} = C({2 * n - 3},{n - 4}); phi bijective onto all words; psi inverts"
        )


if __name__ == "__main__":
    if not __debug__:
        sys.exit("refusing to run under python -O: the checks are assertions")
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 11)
