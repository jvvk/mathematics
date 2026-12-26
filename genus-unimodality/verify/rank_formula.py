"""Check rank B = 2X (Section 7.3) rotation by rotation on small planar graphs of the class.

For each rotation system, X is computed from the facial walks (Euler's formula), and independently B is built on a
basis of the cycle space over F_2 from the rotation orders alone, B(x, y) = sum_e x_e y_e + sum_v sum_{i<j}
x_{e_i(v)} y_{e_j(v)}, and its rank is computed. The two must agree at every rotation. Standard library only.
"""

import sys
from itertools import permutations, product

if sys.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")


def graphs() -> dict[str, list[tuple[int, int]]]:
    k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    prism = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]
    cube = [
        (a, b) for a in range(8) for b in range(a + 1, 8) if bin(a ^ b).count("1") == 1
    ]
    octa = [(a, b) for a in range(6) for b in range(a + 1, 6) if b - a != 3]
    wheel5 = [(0, i) for i in range(1, 6)] + [(i, i % 5 + 1) for i in range(1, 6)]
    wheel6 = [(0, i) for i in range(1, 7)] + [(i, i % 6 + 1) for i in range(1, 7)]
    return {
        "K4": k4,
        "prism": prism,
        "cube": cube,
        "octahedron": octa,
        "W5": wheel5,
        "W6": wheel6,
    }


def genus_from_faces(
    n: int, edges: list[tuple[int, int]], rot: dict[int, list[int]]
) -> int:
    # darts (u, v); successor of dart (u, v) is (v, w) with w following u in the rotation at v
    nxt = {}
    for v, order in rot.items():
        for i, u in enumerate(order):
            nxt[(u, v)] = (v, order[(i + 1) % len(order)])
    seen, faces = set(), 0
    for d in nxt:
        if d in seen:
            continue
        faces += 1
        while d not in seen:
            seen.add(d)
            d = nxt[d]
    chi = n - len(edges) + faces
    assert chi % 2 == 0
    return (2 - chi) // 2


def cycle_basis(n: int, edges: list[tuple[int, int]]) -> list[int]:
    # fundamental cycles of a BFS tree, as bitmasks over edge indices
    adj = {v: [] for v in range(n)}
    for i, (a, b) in enumerate(edges):
        adj[a].append((b, i))
        adj[b].append((a, i))
    parent = {0: (None, None)}
    queue = [0]
    for v in queue:
        for w, i in adj[v]:
            if w not in parent:
                parent[w] = (v, i)
                queue.append(w)
    tree = {i for v, (p, i) in parent.items() if i is not None}

    def path(v: int) -> int:
        m = 0
        while parent[v][0] is not None:
            m ^= 1 << parent[v][1]
            v = parent[v][0]
        return m

    return [
        path(a) ^ path(b) ^ (1 << i) for i, (a, b) in enumerate(edges) if i not in tree
    ]


def rank_f2(rows: list[int]) -> int:
    r, rows = 0, rows[:]
    while rows:
        p = rows.pop()
        if p:
            r += 1
            low = p & -p
            rows = [x ^ p if x & low else x for x in rows]
    return r


def rank_b(
    edges: list[tuple[int, int]], rot: dict[int, list[int]], basis: list[int]
) -> int:
    eid = {frozenset(e): i for i, e in enumerate(edges)}
    bit = lambda m, i: (m >> i) & 1

    def form(x: int, y: int) -> int:
        s = bin(x & y).count("1")
        for v, order in rot.items():
            es = [eid[frozenset((v, u))] for u in order]
            for i in range(len(es)):
                if bit(x, es[i]):
                    for j in range(i + 1, len(es)):
                        s += bit(y, es[j])
        return s & 1

    rows = [sum(form(x, y) << j for j, y in enumerate(basis)) for x in basis]
    for i in range(len(basis)):
        assert form(basis[i], basis[i]) == 0  # alternating
    return rank_f2(rows)


def main() -> None:
    total = 0
    for name, edges in graphs().items():
        n = 1 + max(max(e) for e in edges)
        nbr = {v: [u for e in edges for u in e if v in e and u != v] for v in range(n)}
        basis = cycle_basis(n, edges)
        assert len(basis) == len(edges) - n + 1
        choices = [
            [[nbr[v][0]] + list(p) for p in permutations(nbr[v][1:])] for v in range(n)
        ]
        count = 0
        for combo in product(*choices):
            rot = dict(enumerate(combo))
            x = genus_from_faces(n, edges, rot)
            assert rank_b(edges, rot, basis) == 2 * x, (name, rot)
            count += 1
        print(f"{name}: {count} rotations, rank B = 2X at every one")
        total += count
    print(f"PASS: {total} rotations")


if __name__ == "__main__":
    main()
