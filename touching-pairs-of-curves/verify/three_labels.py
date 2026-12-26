"""Three labels at a time do not suffice (remark after Lemma 2.3 of the paper).

Fix the pair rotations of D_2 (labels 00,01,10,11, i.e. 0..3) and the cyclic order 0,1,2,3 at the root, and
let every curve's meeting order vary over all 3! orders: 6^4 = 1296 diagrams. Counts those whose four
restrictions to three labels are all spherical, and how many of those are not spherical.
"""
from __future__ import annotations

from itertools import combinations, permutations, product

if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")

TYPES = {(0, 1): "2", (0, 2): "2", (0, 3): "0", (1, 2): "1", (1, 3): "2", (2, 3): "2"}
ROT = {"0": "0123", "1": "0321", "2": "0132"}


def faces(labels: list[int], order: dict[int, list[int]]) -> int:
    nxt, mate = {}, {}
    rot = {"O": [("O", x, "out") for x in labels]}
    for x in labels:
        path = ["O"] + [("v", min(x, y), max(x, y)) for y in order[x] if y in labels] + [("e", x)]
        for u, w in zip(path, path[1:]):
            mate[(u, x, "out")] = (w, x, "in")
            mate[(w, x, "in")] = (u, x, "out")
        rot[("e", x)] = [(("e", x), x, "in")]
    for i, j in combinations(labels, 2):
        v = ("v", i, j)
        h = [(v, i, "in"), (v, j, "in"), (v, i, "out"), (v, j, "out")]
        rot[v] = [h[int(c)] for c in ROT[TYPES[i, j]]]
    for ds in rot.values():
        for a, x in enumerate(ds):
            nxt[x] = ds[(a + 1) % len(ds)]
    seen, f = set(), 0
    for s in mate:
        if s not in seen:
            f += 1
            while s not in seen:
                seen.add(s)
                s = nxt[mate[s]]
    return f


def spherical(labels: list[int], order) -> bool:
    m = len(labels)
    return faces(labels, order) == 1 + m * (m - 1) // 2


total = local = bad = 0
for choice in product(*(list(permutations([y for y in range(4) if y != x])) for x in range(4))):
    order = {x: list(choice[x]) for x in range(4)}
    total += 1
    if all(spherical(list(K), order) for K in combinations(range(4), 3)):
        local += 1
        bad += not spherical([0, 1, 2, 3], order)
print(f"{total} order systems; all three-label restrictions spherical: {local}; of those not spherical: {bad}")
assert (total, local, bad) == (1296, 9, 4)
