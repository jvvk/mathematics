"""Builds the full diagram D_d from Rules 1-3 of the paper, for d = 2..8 by default.

For dimension d: builds the full diagram (common origin O, meeting vertices v_ij, leaves), checks every
arc's meeting order is a total order, traces faces of the rotation system, and reports the genus and the
touching graph. Genus 0 means the diagram embeds in the sphere with the prescribed rotations.
"""

from __future__ import annotations

import re
import sys
from itertools import combinations

if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")

TABLE = dict(
    zip(
        ["000", "001", "002", "011", "021", "100", "102", "110", "111", "112", "120", "122", "200", "201", "202", "211", "221"],
        ["001", "100", "001", "100", "100", "001", "001", "111", "111", "111", "110", "011", "001", "100", "001", "100", "100"],
    )
)
EXC = {
    "100": (re.compile(r"1[16]*(12|63)[25]*5"), "110"),
    "111": (re.compile(r"3[34]*(35|41)[16]*6"), "000"),
    "120": (re.compile(r"35[25]*5"), "011"),
}


def bits(x: int, d: int) -> str:
    return format(x, f"0{d}b")


def ptype(a: str, b: str) -> str:
    diff = [c for c in range(len(a)) if a[c] != b[c]]
    if len(diff) == 1:
        return "2"
    last = diff[-1]
    return "0" if (a[last], b[last]) == ("0", "1") else "1"


def triple_out(si: str, sj: str, sk: str, t) -> str:
    p = t(si, sj) + t(si, sk) + t(sj, sk)
    assert p in TABLE, f"word p = {p} missing from Table 1"
    out = TABLE[p]
    if p in EXC:
        word = "".join(
            str(4 * int(x) + 2 * int(y) + int(z))
            for x, y, z in zip(si, sj, sk)
            if not x == y == z
        )
        rx, o = EXC[p]
        if rx.fullmatch(word):
            out = o
    return out


def run(d: int) -> None:
    n = 1 << d
    S = [bits(x, d) for x in range(n)]
    T = {}
    for i, j in combinations(range(n), 2):
        T[i, j] = ptype(S[i], S[j])
    t = lambda a, b: T[int(a, 2), int(b, 2)]
    # before[x][(y,z)] = True if arc x meets y before z; count predecessors per meeting
    rank = [
        [0] * n for _ in range(n)
    ]  # rank[x][y]: number of meetings on x before meeting with y
    for i, j, k in combinations(range(n), 3):
        a, b, c = triple_out(S[i], S[j], S[k], t)
        # arc i: meets j before k iff a == '1'
        if a == "1":
            rank[i][k] += 1
        else:
            rank[i][j] += 1
        # arc j: meets i before k iff b == '1'
        if b == "1":
            rank[j][k] += 1
        else:
            rank[j][i] += 1
        # arc k: meets i before j iff c == '1'
        if c == "1":
            rank[k][j] += 1
        else:
            rank[k][i] += 1
    order = []
    for x in range(n):
        others = [y for y in range(n) if y != x]
        rs = sorted(rank[x][y] for y in others)
        assert rs == list(range(n - 1)), f"arc {x}: meeting order not transitive"
        order.append(sorted(others, key=lambda y: rank[x][y]))
    # darts: (vertex, slot). Build edges as pairs of darts.
    # vertex ids: 'O', ('v', i, j) with i<j, ('e', x)
    rot = {}  # vertex -> list of darts in CCW order
    mate = {}  # dart -> dart at other end of its edge

    def V(x, y):
        return ("v", min(x, y), max(x, y))

    for x in range(n):
        path = ["O"] + [V(x, y) for y in order[x]] + [("e", x)]
        for s in range(len(path) - 1):
            u, w = path[s], path[s + 1]
            du = (u, x, "out")  # leaving u along x away from O
            dw = (w, x, "in")  # arriving at w along x from O side
            mate[du] = dw
            mate[dw] = du
    rot["O"] = [("O", x, "out") for x in range(n)]  # CCW by label
    for x in range(n):
        rot[("e", x)] = [(("e", x), x, "in")]
    for (i, j), ty in T.items():
        v = ("v", i, j)
        h = {0: (v, i, "in"), 1: (v, j, "in"), 2: (v, i, "out"), 3: (v, j, "out")}
        seq = {"2": "0132", "0": "0123", "1": "0321"}[ty]
        rot[v] = [h[int(c)] for c in seq]
    nxt = {}
    for v, ds in rot.items():
        for a in range(len(ds)):
            nxt[ds[a]] = ds[(a + 1) % len(ds)]
    seen = set()
    faces = 0
    for start in mate:
        if start in seen:
            continue
        faces += 1
        h = start
        while h not in seen:
            seen.add(h)
            h = nxt[mate[h]]
    q = n * (n - 1) // 2
    Vn, En = 1 + n + q, len(mate) // 2
    chi = Vn - En + faces
    touches = sum(1 for ty in T.values() if ty == "2")
    cube = all((T[i, j] == "2") == (bin(i ^ j).count("1") == 1) for i, j in T)
    assert chi == 2 and cube and touches == d * (1 << (d - 1)), (d, chi, cube, touches)
    print(
        f"d={d} n={n} V={Vn} E={En} F={faces} chi={chi} genus={(2 - chi) // 2} touches={touches} "
        f"touching graph = Q_d: {cube}",
        flush=True,
    )


if __name__ == "__main__":
    lo, hi = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (2, 8)
    for d in range(lo, hi + 1):
        run(d)
