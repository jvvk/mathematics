#!/usr/bin/env python3
"""Certificate for every finite claim in simple-22gon-invisible-points.tex (the simple 22-gon R, points P=(0,0), Q=(2,2)).

Written fresh for the release; shares no code with claude-check/check22.py or codex-route-3/room22.py.
Exact integer and rational arithmetic throughout. Every claim is asserted against a literal copied from
the note; the script exits non-zero on the first failure and prints PASS lines otherwise.

Claims certified (simple-22gon-invisible-points.tex section in brackets):
  C1  [Fig. 1, Sec. 2] the 22 listed corners bound a simple polygon, every corner a genuine turn, 22 sides
  C2  [Sec. 2] the room is exactly the 15 coloured unit squares; its boundary has 28 unit edges
  C3  [Sec. 2] P and Q are each a corner of four squares of R (interior points)
  C4  [Lemma 1] the colouring obeys the transposition rule on all 60 square sides
  C5  [Lemma 2] the passable grid points are exactly the eight in the table, with the stated colours;
                odd ones monochromatic, even ones inside one class {A,B} or {D,E}
  C6  [Thm 1 + Remark 1] class(P) != class(Q), class(P) != class(-2,2), class(Q) != class(0,4)
  C7  [Remark 3] exact ray trace, all primitive (a,b) with |a|,|b| <= 12, up to 3000 reflections:
                no ray from P reaches Q; some ray from P reaches (0,4) (control)
"""

from __future__ import annotations

import sys
from collections.abc import Iterator
from fractions import Fraction
from math import gcd

Point = tuple[int, int]

# ---- literals copied from simple-22gon-invisible-points.tex -------------------------------------------------------------------
CORNERS: list[Point] = [
    (-3, 1),
    (-2, 1),
    (-2, 0),
    (-1, 0),
    (-1, -1),
    (1, -1),
    (1, 0),
    (2, 0),
    (2, 1),
    (3, 1),
    (3, 3),
    (2, 3),
    (2, 4),
    (1, 4),
    (1, 5),
    (0, 5),
    (0, 3),
    (1, 3),
    (1, 1),
    (-1, 1),
    (-1, 2),
    (-3, 2),
]
SIDES = 22
SQUARES = 15
BOUNDARY_UNIT_EDGES = 28
COLOUR: dict[
    Point, str
] = {  # lower-left corner of the unit square -> letter (TikZ list in Fig. 1)
    (0, 4): "A",
    (-1, -1): "A",
    (0, -1): "A",
    (0, 3): "B",
    (-1, 0): "B",
    (0, 0): "B",
    (1, 3): "C",
    (-2, 0): "C",
    (1, 0): "C",
    (1, 2): "D",
    (-2, 1): "D",
    (1, 1): "D",
    (2, 2): "E",
    (-3, 1): "E",
    (2, 1): "E",
}
SIGMA: dict[tuple[str, int], str] = {
    ("H", 0): "AB",
    ("V", 1): "BC",
    ("H", 1): "CD",
    ("V", 0): "DE",
}
TABLE: dict[Point, str] = {  # Lemma 2: passable point -> sorted colours of its squares
    (0, 0): "AABB",
    (0, 4): "AB",
    (2, 2): "DDEE",
    (-2, 2): "DE",
    (0, -1): "AA",
    (0, 1): "BB",
    (1, 2): "DD",
    (3, 2): "EE",
}
P: Point = (0, 0)
Q: Point = (2, 2)
CONTROL: Point = (0, 4)
RAY_RADIUS = 12
RAY_BOUNCES = 3000
# -------------------------------------------------------------------------------------------------------


def fail(msg: str) -> None:
    print("FAIL", msg)
    sys.exit(1)


def ok(msg: str) -> None:
    print("PASS", msg)


def unit_edges_of_polygon(vs: list[Point]) -> list[frozenset[Point]]:
    out: list[frozenset[Point]] = []
    for (x1, y1), (x2, y2) in zip(vs, vs[1:] + vs[:1]):
        if x1 != x2 and y1 != y2:
            fail(f"side {(x1, y1)}-{(x2, y2)} is not axis-parallel")
        steps = abs(x2 - x1) + abs(y2 - y1)
        dx, dy = (x2 - x1) // steps, (y2 - y1) // steps
        out += [
            frozenset(
                {(x1 + k * dx, y1 + k * dy), (x1 + (k + 1) * dx, y1 + (k + 1) * dy)}
            )
            for k in range(steps)
        ]
    return out


def winding_inside(vs: list[Point], px: Fraction, py: Fraction) -> bool:
    """Winding number of the polygon about a point off the boundary (non-zero = inside)."""
    w = 0
    for (x1, y1), (x2, y2) in zip(vs, vs[1:] + vs[:1]):
        cross = (x2 - x1) * (py - y1) - (px - x1) * (y2 - y1)
        if y1 <= py < y2 and cross > 0:
            w += 1
        elif y2 <= py < y1 and cross < 0:
            w -= 1
    return w != 0


def neighbours(sq: Point) -> Iterator[tuple[tuple[str, int], Point]]:
    """(line type of the shared side, neighbouring square) for the four sides of unit square sq."""
    x, y = sq
    yield ("H", y % 2), (x, y - 1)
    yield ("H", (y + 1) % 2), (x, y + 1)
    yield ("V", x % 2), (x - 1, y)
    yield ("V", (x + 1) % 2), (x + 1, y)


def swap(t: tuple[str, int], c: str) -> str:
    a, b = SIGMA[t]
    return b if c == a else a if c == b else c


def squares_at(p: Point, room: set[Point]) -> list[Point]:
    x, y = p
    return [s for s in ((x - 1, y - 1), (x, y - 1), (x - 1, y), (x, y)) if s in room]


def klass(p: Point, room: set[Point]) -> str:
    cols = {COLOUR[s] for s in squares_at(p, room)}
    for k in ("AB", "DE"):
        if cols <= set(k):
            return k
    fail(f"point {p} has colours {sorted(cols)} outside one class")
    return ""


def trace(room: set[Point], corners: set[Point], a: int, b: int, target: Point) -> str:
    """Exact billiard from P in direction (a,b), stepping cell by cell.

    Returns "hit" (meets target), "corner" (absorbed) or "open" (RAY_BOUNCES reflections, neither)."""
    pos = (Fraction(P[0]), Fraction(P[1]))
    d = [a, b]
    reflections = 0
    while reflections < RAY_BOUNCES:
        # parameter to the next vertical and horizontal grid line
        tx = (
            (pos[0] // 1 + 1 - pos[0])
            if d[0] > 0
            else (pos[0] - (-((-pos[0]) // 1) - 1))
        ) / abs(d[0])
        ty = (
            (pos[1] // 1 + 1 - pos[1])
            if d[1] > 0
            else (pos[1] - (-((-pos[1]) // 1) - 1))
        ) / abs(d[1])
        t = min(tx, ty)
        pos = (pos[0] + t * d[0], pos[1] + t * d[1])
        sx = 1 if d[0] > 0 else -1
        sy = 1 if d[1] > 0 else -1
        if tx == ty:  # at a grid point
            g = (int(pos[0]), int(pos[1]))
            if g == target:
                return "hit"
            if g in corners:
                return "corner"
            # cell ahead diagonally (lower-left corner), and the two side cells
            ahead = (g[0] if sx > 0 else g[0] - 1, g[1] if sy > 0 else g[1] - 1)
            if ahead in room:
                continue
            side_x = (g[0] if sx > 0 else g[0] - 1, g[1] - 1 if sy > 0 else g[1])
            side_y = (g[0] - 1 if sx > 0 else g[0], g[1] if sy > 0 else g[1] - 1)
            if side_x in room and side_y not in room:
                d[1] = -d[1]
                reflections += 1
            elif side_y in room and side_x not in room:
                d[0] = -d[0]
                reflections += 1
            else:
                fail(f"ray stuck at non-corner grid point {g}")
            continue
        # crossing a single grid line away from grid points
        here_x, here_y = pos
        if t == tx:
            x = int(here_x)
            nxt = (x if sx > 0 else x - 1, int(here_y // 1))
            if nxt not in room:
                d[0] = -d[0]
                reflections += 1
        else:
            y = int(here_y)
            nxt = (int(here_x // 1), y if sy > 0 else y - 1)
            if nxt not in room:
                d[1] = -d[1]
                reflections += 1
    return "open"


def check_against_note(path: str) -> None:
    """C0: the literals above are the ones printed in simple-22gon-invisible-points.tex (caption corners, TikZ squares and wall path)."""
    import re
    from pathlib import Path as _P

    tex = _P(path).read_text()
    cap = re.search(r"The corners in order\s+are (.*?)\.\}", tex, re.S)
    if cap is None:
        fail("caption corner list not found in simple-22gon-invisible-points.tex")
    cap_pts = [(int(a), int(b)) for a, b in re.findall(r"\((-?\d+),\s*(-?\d+)\)", cap.group(1))]
    if cap_pts != CORNERS:
        fail("caption corner list differs from CORNERS")
    sq = re.search(r"\\foreach \\x/\\y/\\c in \{(.*?)\}", tex)
    if sq is None:
        fail("TikZ square list not found")
    tikz = {(int(x), int(y)): c for x, y, c in (t.split("/") for t in sq.group(1).split(","))}
    if tikz != COLOUR:
        fail("TikZ colouring differs from COLOUR")
    path_m = re.search(r"\\draw\[very thick\] (.*?)--cycle;", tex, re.S)
    if path_m is None:
        fail("TikZ wall path not found")
    wall = [(int(a), int(b)) for a, b in re.findall(r"\((-?\d+),(-?\d+)\)", path_m.group(1))]
    if wall != CORNERS:
        fail("TikZ wall path differs from CORNERS")
    ok("C0 caption corners, TikZ wall path and TikZ colouring match the literals")


def main() -> None:
    note = sys.argv[1] if len(sys.argv) > 1 else str(__import__("pathlib").Path(__file__).resolve().parent.parent / "paper" / "simple-22gon-invisible-points.tex")
    check_against_note(note)
    # C1 polygon
    if len(CORNERS) != SIDES or len(set(CORNERS)) != SIDES:
        fail("corner list length / repeats")
    for i in range(SIDES):
        (ax, ay), (bx, by), (cx, cy) = (
            CORNERS[i - 1],
            CORNERS[i],
            CORNERS[(i + 1) % SIDES],
        )
        if (bx - ax) * (cy - by) - (by - ay) * (cx - bx) == 0:
            fail(f"corner {CORNERS[i]} is not a genuine turn")
    edges = unit_edges_of_polygon(CORNERS)
    if len(set(edges)) != len(edges):
        fail("a unit edge is traversed twice")
    deg: dict[Point, int] = {}
    for e in edges:
        for p in e:
            deg[p] = deg.get(p, 0) + 1
    if set(deg.values()) != {2}:
        fail("boundary self-touches (a grid point meets more than two unit edges)")
    # single closed curve: walk it
    adj: dict[Point, list[Point]] = {}
    for e in edges:
        u, v = tuple(e)
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    start = CORNERS[0]
    prev, cur, n = start, adj[start][0], 1
    while cur != start:
        prev, cur, n = cur, [w for w in adj[cur] if w != prev][0], n + 1
    if n != len(edges):
        fail("boundary is not one closed curve")
    ok(f"C1 simple polygon, {SIDES} genuine sides, one closed boundary curve")

    # C2 squares
    xs = range(min(x for x, _ in CORNERS) - 1, max(x for x, _ in CORNERS) + 1)
    ys = range(min(y for _, y in CORNERS) - 1, max(y for _, y in CORNERS) + 1)
    room = {
        (x, y)
        for x in xs
        for y in ys
        if winding_inside(CORNERS, Fraction(2 * x + 1, 2), Fraction(2 * y + 1, 2))
    }
    if len(room) != SQUARES or room != set(COLOUR):
        fail(
            f"room has {len(room)} squares, colour list mismatch {sorted(room ^ set(COLOUR))}"
        )
    sq_boundary = (
        {frozenset({(x, y), (x + 1, y)}) for x, y in room if (x, y - 1) not in room}
        | {
            frozenset({(x, y + 1), (x + 1, y + 1)})
            for x, y in room
            if (x, y + 1) not in room
        }
        | {frozenset({(x, y), (x, y + 1)}) for x, y in room if (x - 1, y) not in room}
        | {
            frozenset({(x + 1, y), (x + 1, y + 1)})
            for x, y in room
            if (x + 1, y) not in room
        }
    )
    if sq_boundary != set(edges) or len(edges) != BOUNDARY_UNIT_EDGES:
        fail(f"square boundary {len(sq_boundary)} unit edges, polygon {len(edges)}, note says {BOUNDARY_UNIT_EDGES}")
    ok(
        f"C2 room = the {SQUARES} coloured squares, boundary {BOUNDARY_UNIT_EDGES} unit edges"
    )

    # C3 interior points
    for p in (P, Q):
        if len(squares_at(p, room)) != 4:
            fail(f"{p} is not interior")
    ok("C3 P and Q each meet four squares")

    # C4 Lemma 1
    checked = 0
    for s, c in COLOUR.items():
        for t, nb in neighbours(s):
            want = swap(t, c)
            if nb in room and COLOUR[nb] != want:
                fail(f"Lemma 1: {s}{c} across {t} has {COLOUR[nb]}, want {want}")
            if nb not in room and want != c:
                fail(f"Lemma 1: wall of {s}{c} on {t} does not fix {c}")
            checked += 1
    if checked != 4 * SQUARES:
        fail("side count")
    ok(f"C4 Lemma 1 on all {checked} square sides")

    # C5 Lemma 2
    grid = {
        p
        for s in room
        for p in (
            (s[0], s[1]),
            (s[0] + 1, s[1]),
            (s[0], s[1] + 1),
            (s[0] + 1, s[1] + 1),
        )
    }
    corners = set(CORNERS)
    passable = grid - corners
    if passable != set(TABLE):
        fail(f"passable points {sorted(passable)} != table {sorted(TABLE)}")
    for p, cols in TABLE.items():
        got = "".join(sorted(COLOUR[s] for s in squares_at(p, room)))
        if got != cols:
            fail(f"Lemma 2 table at {p}: {got} != {cols}")
        if p[0] % 2 or p[1] % 2:
            if len(set(got)) != 1:
                fail(f"odd point {p} not monochromatic")
        else:
            klass(p, room)
    ok(f"C5 Lemma 2: {len(passable)} passable points, colours as tabulated")

    # C6 classes
    if (
        klass(P, room) != "AB"
        or klass(Q, room) != "DE"
        or klass((-2, 2), room) != "DE"
        or klass((0, 4), room) != "AB"
    ):
        fail("class separation")
    ok("C6 class(P)=AB, class(Q)=DE, class(-2,2)=DE, class(0,4)=AB")

    # C7 ray trace
    dirs = [
        (a, b)
        for a in range(-RAY_RADIUS, RAY_RADIUS + 1)
        for b in range(-RAY_RADIUS, RAY_RADIUS + 1)
        if a and b and gcd(a, b) == 1
    ]
    ends_q = [trace(room, corners, a, b, Q) for a, b in dirs]
    hits_q = ends_q.count("hit")
    hits_c = [trace(room, corners, a, b, CONTROL) for a, b in dirs].count("hit")
    if hits_q != 0:
        fail(f"{hits_q} rays from P reach Q")
    if hits_c == 0:
        fail(f"control: no ray from P reaches {CONTROL}")
    ok(
        f"C7 {len(dirs)} directions, up to {RAY_BOUNCES} reflections: 0 reach Q "
        f"({ends_q.count('corner')} end in a corner, {ends_q.count('open')} still running); "
        f"{hits_c} reach (0,4)"
    )
    print("ALL PASS")


if __name__ == "__main__":
    main()
