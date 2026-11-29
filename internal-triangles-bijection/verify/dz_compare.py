"""The bijection implicit in Dershowitz and Zaks (1989), specialised, and how it differs from ours.

Dershowitz and Zaks, Patterns in trees, Discrete Appl. Math. 25 (1989), Sec. 3.4, count occurrences of a t-ary pattern
with u internal nodes and w open slots in t-ary trees with r internal nodes as C(t(r-u)+w, r-u), by the cycle lemma.
Our marked configuration (a node p whose right child v has two non-empty children) is such a pattern with t = 2, u = 4,
w = 5, so with r = n it gives C(2n-3, n-4). Their proof, specialised, is a bijection: collapse the pattern to one letter
P with five slots, read the tree in preorder (I = other internal node, L = leaf), rotate the word to start at P, drop
P, and write I = U, L = D. This script checks, for 4 <= n <= N:

  1. that map is injective onto the words with n-4 letters U and n+1 letters D (so it is the bijection they imply);
  2. our map phi (bijection.py) differs from it, as stated in the paper: for 5 <= n <= 9 the two words agree on at most
     two marked trees, no fixed reversal or letter exchange identifies the maps, and at n = 9 ours is a cyclic rotation
     of theirs for exactly 180 of the 3003 marked trees.

Run: python3 dz_compare.py [N]   (default 9).
"""

from __future__ import annotations

import os
import sys
from math import comb

if not __debug__:
    raise SystemExit("FAIL: assertions are required; do not run under python -O")

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bijection import marked_pairs, phi


def dz(T, path) -> str:
    """The specialised Dershowitz-Zaks word of a marked tree."""
    p_path = path[:-1]
    out: list[str] = []

    def pre(t, pp):
        if t is None:
            out.append("L")
            return
        if pp == p_path:
            out.append("P")
            v = t[1]
            pre(t[0], pp + ("L",))
            for sub in (v[0][0], v[0][1], v[1][0], v[1][1]):
                pre(sub, ("#",))
            return
        out.append("I")
        pre(t[0], pp + ("L",))
        pre(t[1], pp + ("R",))

    pre(T, ())
    w = "".join(out)
    assert w.count("P") == 1
    i = w.index("P")
    return (w[i + 1 :] + w[:i]).replace("I", "U").replace("L", "D")


def main(N: int) -> None:
    def rev(w):
        return w[::-1]

    def comp(w):
        return w.translate(str.maketrans("UD", "DU"))

    for n in range(4, N + 1):
        pairs = list(marked_pairs(n))
        ours = [phi(T, p) for T, p in pairs]
        theirs = [dz(T, p) for T, p in pairs]
        target = comb(2 * n - 3, n - 4)
        assert len(pairs) == target, (n, len(pairs))
        assert len(set(theirs)) == target, ("DZ map not injective", n)
        assert all(w.count("U") == n - 4 and w.count("D") == n + 1 for w in theirs), n
        same = sum(a == b for a, b in zip(ours, theirs))
        variants = {
            "reversed": sum(rev(a) == b for a, b in zip(ours, theirs)),
            "complemented": sum(comp(a) == b for a, b in zip(ours, theirs)),
            "rotated": sum(b in a + a for a, b in zip(ours, theirs)),
        }
        if n >= 5:
            assert same <= 2, ("more than two agreements", n, same)
            assert variants["reversed"] < target and variants["complemented"] < target, ("a fixed transformation identifies the maps", n)
        if n == 9:
            assert variants["rotated"] == 180, ("rotation count at n = 9 differs from the paper", variants["rotated"])
        print(
            f"n={n}: {target} marked trees; DZ map bijective; agrees with phi on {same}; {variants}",
            flush=True,
        )
    print("DZ COMPARISON DONE")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
