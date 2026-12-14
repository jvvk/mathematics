#!/usr/bin/env python3
"""Exact checks of the finite claims in simple-22gon-invisible-points.tex (the simple 22-gon R, P, Q).

Shares no code with the programs that found the room. Every datum is read from the TeX source, so a change to
the printed room, colouring, transpositions, table, points or bounds is checked as printed. Exact integer and
rational arithmetic; exits nonzero at the first failure.

  C0  the caption's corner list and the TikZ wall path agree
  C1  [Sec. 2] the corners bound a simple polygon (one closed curve, every corner a genuine turn) with the number
      of sides stated in Theorem 1
  C2  [Sec. 2] the room is exactly the coloured squares of Figure 1, with the stated numbers of squares and
      boundary unit edges
  C3  [Sec. 2] P and Q, as stated in Theorem 1, each meet four squares of R
  C4  [Lemma 2] the colouring obeys the printed transpositions on every square side
  C5  [Lemma 3] the passable grid points and their colours are exactly the printed table; odd ones
      monochromatic, even ones in one class {A,B} or {D,E}
  C6  [Theorem 1, Remark on invisibility] class(P) != class(Q), class(P) != class(-2,2), class(Q) != class(0,4)
  C7  [Remark on folding] R is the tile S and its mirror images in x=0 and y=2, letters = folded squares A..E;
      P, (0,4) fold to (0,0) and Q, (-2,2) to (2,2); the four odd passable points fold to 90-degree corners of S
  C8  [Remark on lattice rooms] the four listed wall points are the odd passable points; the only nontrivial
      symmetry of R is the reflection in the printed line, it swaps P and Q and fixes none of the four points;
      the ray from P along x=0 returns to P
  C9  [Remark on the ray trace] every primitive direction (a,b) with |a|,|b| <= bound (axial ones included), up
      to the printed number of reflections: none reaches Q; some reach the printed control point
"""

from __future__ import annotations

import re
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path

Point = tuple[int, int]
PT = r"\((-?\d+),\s*(-?\d+)\)"


def fail(msg: str) -> None:
    print("FAIL", msg)
    sys.exit(1)


def ok(msg: str) -> None:
    print("PASS", msg)


def grab(pattern: str, tex: str, what: str) -> re.Match[str]:
    m = re.search(pattern, tex, re.DOTALL)
    if m is None:
        fail(f"{what} not found in the TeX")
    assert m is not None
    return m


def points(text: str) -> list[Point]:
    return [(int(a), int(b)) for a, b in re.findall(PT, text)]


class Note:
    """Every datum the checks use, read from the TeX."""

    def __init__(self, tex: str) -> None:
        self.corners = points(
            grab(r"The corners in order\s+are (.*?)\.\}", tex, "caption corners").group(
                1
            )
        )
        self.wall = points(
            grab(r"\\draw\[very thick\] (.*?)--cycle;", tex, "TikZ wall path").group(1)
        )
        sq = grab(r"\\foreach \\x/\\y/\\c in \{(.*?)\}", tex, "TikZ squares").group(1)
        self.colour: dict[Point, str] = {}
        for t in sq.split(","):
            x, y, c = t.split("/")
            self.colour[(int(x), int(y))] = c
        thm = grab(r"\\begin\{theorem\}(.*?)\\end\{theorem\}", tex, "Theorem 1").group(
            1
        )
        self.sides = int(grab(r"with (\d+) sides", thm, "side count").group(1))
        self.P = points(grab(r"\$P=(\(-?\d+,-?\d+\))\$", thm, "P").group(1))[0]
        self.Q = points(grab(r"\$Q=(\(-?\d+,-?\d+\))\$", thm, "Q").group(1))[0]
        self.squares = int(
            grab(r"union of the (\d+) closed unit squares", tex, "square count").group(
                1
            )
        )
        self.edges = int(
            grab(r"boundary consists of\s+(\d+) unit edges", tex, "edge count").group(1)
        )
        self.sigma: dict[tuple[str, int], str] = {}
        for d, k, a, b in re.findall(r"\\sigma_\{([HV])_(\d)\}=\((\w)\\,(\w)\)", tex):
            self.sigma[(d, int(k))] = a + b
        if len(self.sigma) != 4:
            fail(f"expected four transpositions, read {self.sigma}")
        tab = grab(r"\\midrule(.*?)\\bottomrule", tex, "Lemma 3 table").group(1)
        self.table: dict[Point, str] = {}
        self.table_labels: dict[str, Point] = {}
        for row in tab.split(r"\\"):
            cells = [c.strip() for c in row.split("&")]
            if len(cells) != 4:
                continue
            for pc, cc in ((cells[0], cells[1]), (cells[2], cells[3])):
                self.table[points(pc)[0]] = "".join(sorted(re.findall(r"[A-E]", cc)))
                lab = re.search(r"([PQ])=", pc)
                if lab:
                    self.table_labels[lab.group(1)] = points(pc)[0]
        fold = grab(
            r"\\label\{rem:fold\}(.*?)\\end\{remark\}", tex, "folding remark"
        ).group(1)
        self.tile = points(
            grab(r"lower left corners (.*?)\. Then", fold, "tile S").group(1)
        )
        mirrors = grab(r"lines \$x=(-?\d+)\$ and \$y=(-?\d+)\$", fold, "mirror lines")
        self.mirror_x, self.mirror_y = int(mirrors.group(1)), int(mirrors.group(2))
        fp = grab(
            r"The points \$P\$ and \$(\(-?\d+,-?\d+\))\$ fold to \$(\(-?\d+,-?\d+\))\$,\s+and \$Q\$ and "
            r"\$(\(-?\d+,-?\d+\))\$ to \$(\(-?\d+,-?\d+\))\$",
            fold,
            "fold images",
        )
        self.fold_pairs = [
            ((self.P, points(fp.group(1))[0]), points(fp.group(2))[0]),
            ((self.Q, points(fp.group(3))[0]), points(fp.group(4))[0]),
        ]
        lat = grab(
            r"not a lattice room(.*?)\\end\{remark\}", tex, "lattice remark"
        ).group(1)
        self.odd_listed = points(
            grab(r"the wall points (.*?) have an odd", lat, "odd wall points").group(1)
        )
        inv = grab(
            r"that \$(\(-?\d+,-?\d+\))\$ is invisible from \$([PQ])\$ and that \$(\(-?\d+,-?\d+\))\$ is"
            r"\s+invisible from\s+\$([PQ])\$",
            lat,
            "invisibility sentence",
        )
        self.invisible = [
            (points(inv.group(1))[0], inv.group(2)),
            (points(inv.group(3))[0], inv.group(4)),
        ]
        self.sym_c = int(
            grab(
                r"reflection in the line \$x\+y=(-?\d+)\$", lat, "symmetry line"
            ).group(1)
        )
        self.self_vis = points(
            grab(
                r"along the line \$x=0\$ reflects at \$(\(-?\d+,-?\d+\))\$",
                lat,
                "self-visibility point",
            ).group(1)
        )[0]
        ray = grab(
            r"An exact ray trace(.*?)\\end\{remark\}", tex, "ray-trace remark"
        ).group(1)
        self.ndirs = int(
            grab(r"each of the (\d+) primitive", ray, "direction count").group(1)
        )
        self.radius = int(grab(r"\|a\|,\|b\|\\le (\d+)", ray, "radius").group(1))
        self.bounces = int(
            grab(r"up to (\d+) reflections", ray, "reflections").group(1)
        )
        self.control = points(
            grab(r"rays from \$P\$ to\s+\$(\(-?\d+,-?\d+\))\$", ray, "control").group(1)
        )[0]


def unit_edges(vs: list[Point]) -> list[frozenset[Point]]:
    out: list[frozenset[Point]] = []
    for (x1, y1), (x2, y2) in zip(vs, vs[1:] + vs[:1]):
        if x1 != x2 and y1 != y2:
            fail(f"side {(x1, y1)}-{(x2, y2)} is not axis-parallel")
        n = abs(x2 - x1) + abs(y2 - y1)
        dx, dy = (x2 - x1) // n, (y2 - y1) // n
        out += [
            frozenset(
                {(x1 + k * dx, y1 + k * dy), (x1 + (k + 1) * dx, y1 + (k + 1) * dy)}
            )
            for k in range(n)
        ]
    return out


def inside(vs: list[Point], px: Fraction, py: Fraction) -> bool:
    w = 0
    for (x1, y1), (x2, y2) in zip(vs, vs[1:] + vs[:1]):
        cross = (x2 - x1) * (py - y1) - (px - x1) * (y2 - y1)
        if y1 <= py < y2 and cross > 0:
            w += 1
        elif y2 <= py < y1 and cross < 0:
            w -= 1
    return w != 0


def squares_at(p: Point, room: set[Point]) -> list[Point]:
    x, y = p
    return [s for s in ((x - 1, y - 1), (x, y - 1), (x - 1, y), (x, y)) if s in room]


def trace(
    room: set[Point],
    corners: set[Point],
    start: Point,
    a: int,
    b: int,
    target: Point,
    limit: int,
) -> str:
    """Exact billiard from start in direction (a,b): 'hit', 'corner', or 'open' after limit reflections."""
    pos = (Fraction(start[0]), Fraction(start[1]))
    d = [a, b]
    refl = 0
    big = Fraction(10**9)

    def to_next(c: Fraction, v: int) -> Fraction:
        if v == 0:
            return big
        nxt = (c // 1 + 1) if v > 0 else (-((-c) // 1) - 1)
        return (nxt - c) / v

    while refl < limit:
        tx, ty = to_next(pos[0], d[0]), to_next(pos[1], d[1])
        t = min(tx, ty)
        pos = (pos[0] + t * d[0], pos[1] + t * d[1])
        sx = 1 if d[0] > 0 else -1
        sy = 1 if d[1] > 0 else -1
        if pos[0].denominator == 1 and pos[1].denominator == 1:  # a grid point
            g = (int(pos[0]), int(pos[1]))
            if g == target:
                return "hit"
            if g in corners:
                return "corner"
            if (
                d[0] == 0 or d[1] == 0
            ):  # axial ray: the two cells ahead, on either side of the ray
                if d[0] == 0:
                    ahead = [
                        (g[0] - 1, g[1] if sy > 0 else g[1] - 1),
                        (g[0], g[1] if sy > 0 else g[1] - 1),
                    ]
                else:
                    ahead = [
                        (g[0] if sx > 0 else g[0] - 1, g[1] - 1),
                        (g[0] if sx > 0 else g[0] - 1, g[1]),
                    ]
                present = [c in room for c in ahead]
                if not any(present):
                    d = [-d[0], -d[1]]
                    refl += 1
                elif not all(present):
                    fail(f"axial ray runs along a wall at {g}")
                continue
            ahead_c = (g[0] if sx > 0 else g[0] - 1, g[1] if sy > 0 else g[1] - 1)
            if ahead_c in room:
                continue
            side_x = (
                ahead_c[0],
                ahead_c[1] - sy,
            )  # beyond the vertical line, same row as now
            side_y = (
                ahead_c[0] - sx,
                ahead_c[1],
            )  # beyond the horizontal line, same column as now
            if side_x in room and side_y not in room:
                d[1] = -d[1]
            elif side_y in room and side_x not in room:
                d[0] = -d[0]
            else:
                fail(f"ray stuck at a non-corner grid point {g}")
            refl += 1
            continue
        if t == tx:  # crossing a vertical line
            cell = (int(pos[0]) if sx > 0 else int(pos[0]) - 1, int(pos[1] // 1))
            if cell not in room:
                d[0] = -d[0]
                refl += 1
        else:  # crossing a horizontal line
            cell = (int(pos[0] // 1), int(pos[1]) if sy > 0 else int(pos[1]) - 1)
            if cell not in room:
                d[1] = -d[1]
                refl += 1
    return "open"


def main() -> None:
    tex_path = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).resolve().parent.parent
        / "paper"
        / "simple-22gon-invisible-points.tex"
    )
    n = Note(tex_path.read_text())
    V = n.corners
    cs = set(V)

    # C0
    if n.wall != V:
        fail("caption corners and TikZ wall path differ")
    ok("C0 caption corners = TikZ wall path")

    # C1
    if len(V) != n.sides or len(cs) != n.sides:
        fail(f"{len(V)} corners listed, Theorem 1 says {n.sides} sides")
    for i in range(len(V)):
        (ax, ay), (bx, by), (cx, cy) = V[i - 1], V[i], V[(i + 1) % len(V)]
        if (bx - ax) * (cy - by) - (by - ay) * (cx - bx) == 0:
            fail(f"corner {V[i]} is not a genuine turn")
    edges = unit_edges(V)
    if len(set(edges)) != len(edges):
        fail("a unit edge is traversed twice")
    deg: dict[Point, int] = {}
    for e in edges:
        for p in e:
            deg[p] = deg.get(p, 0) + 1
    if set(deg.values()) != {2}:
        fail("a boundary grid point meets more than two unit edges")
    ok(
        f"C1 simple polygon, {n.sides} genuine sides; the corner walk covers its {len(edges)} unit edges once each"
    )

    # C2
    xs = range(min(x for x, _ in V) - 1, max(x for x, _ in V) + 1)
    ys = range(min(y for _, y in V) - 1, max(y for _, y in V) + 1)
    room = {
        (x, y)
        for x in xs
        for y in ys
        if inside(V, Fraction(2 * x + 1, 2), Fraction(2 * y + 1, 2))
    }
    if room != set(n.colour) or len(room) != n.squares:
        fail(
            f"room has {len(room)} squares, Figure 1 colours {len(n.colour)}, text says {n.squares}"
        )
    bnd = (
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
    if bnd != set(edges) or len(edges) != n.edges:
        fail(
            f"boundary: squares give {len(bnd)} unit edges, polygon {len(edges)}, text says {n.edges}"
        )
    ok(f"C2 room = the {n.squares} coloured squares, {n.edges} boundary unit edges")

    # C3
    for p in (n.P, n.Q):
        if len(squares_at(p, room)) != 4:
            fail(f"{p} is not interior")
    ok(f"C3 P={n.P} and Q={n.Q} each meet four squares")

    # C4
    def swap(t: tuple[str, int], c: str) -> str:
        a, b = n.sigma[t]
        return b if c == a else a if c == b else c

    for (x, y), c in n.colour.items():
        for t, nb in (
            (("H", y % 2), (x, y - 1)),
            (("H", (y + 1) % 2), (x, y + 1)),
            (("V", x % 2), (x - 1, y)),
            (("V", (x + 1) % 2), (x + 1, y)),
        ):
            want = swap(t, c)
            if nb in room and n.colour[nb] != want:
                fail(
                    f"Lemma 2: square {(x, y)} ({c}) across {t}: {n.colour[nb]}, rule gives {want}"
                )
            if nb not in room and want != c:
                fail(f"Lemma 2: wall of square {(x, y)} ({c}) on {t} does not fix {c}")
    ok(f"C4 Lemma 2 on all {4 * len(room)} square sides")

    # C5
    grid = {(s[0] + i, s[1] + j) for s in room for i in (0, 1) for j in (0, 1)}
    passable = grid - cs
    if passable != set(n.table):
        fail(f"passable points {sorted(passable)} != table {sorted(n.table)}")

    def klass(p: Point) -> str:
        cols = {n.colour[s] for s in squares_at(p, room)}
        for k in ("AB", "DE"):
            if cols <= set(k):
                return k
        fail(f"{p} has colours {sorted(cols)}, not inside one class")
        return ""

    for p, cols in n.table.items():
        got = "".join(sorted(n.colour[s] for s in squares_at(p, room)))
        if got != cols:
            fail(f"Lemma 3 table at {p}: squares give {got}, printed {cols}")
        if p[0] % 2 or p[1] % 2:
            if len(set(got)) != 1:
                fail(f"odd point {p} is not monochromatic")
        else:
            klass(p)
    ok(f"C5 Lemma 3: {len(passable)} passable points, colours as printed")

    # C6
    if n.table_labels != {"P": n.P, "Q": n.Q}:
        fail(f"Lemma 3 table labels {n.table_labels} differ from Theorem 1's P={n.P}, Q={n.Q}")
    if klass(n.P) == klass(n.Q):
        fail("P and Q are in the same class")
    named = {"P": n.P, "Q": n.Q}
    for x, who in n.invisible:
        if x not in passable or klass(x) == klass(named[who]):
            fail(f"Remark 5: {x} is not separated from {who} by the classes")
    ok(
        f"C6 class(P)={klass(n.P)}, class(Q)={klass(n.Q)}; table labels match; "
        + ", ".join(f"{x} invisible from {w} (class {klass(x)})" for x, w in n.invisible)
    )

    # C7 folding onto the tile S
    tile = {s: "ABCDE"[i] for i, s in enumerate(n.tile)}
    mx, my = n.mirror_x, n.mirror_y
    fold_sq: dict[Point, Point] = {s: s for s in tile}
    fold_sq.update({(2 * mx - x - 1, y): (x, y) for x, y in tile})
    fold_sq.update({(x, 2 * my - y - 1): (x, y) for x, y in tile})
    if set(fold_sq) != room or len(fold_sq) != 3 * len(tile):
        fail("R is not S together with its two mirror images")
    if any(n.colour[s] != tile[f] for s, f in fold_sq.items()):
        fail("a letter of R is not the letter of the square it folds onto")

    def fold_point(p: Point) -> set[Point]:
        """Images in S of grid point p, through each square of R at p."""
        out: set[Point] = set()
        for s in squares_at(p, room):
            f = fold_sq[s]
            fx = p[0] if f[0] == s[0] else 2 * mx - p[0]
            fy = p[1] if f[1] == s[1] else 2 * my - p[1]
            out.add((fx, fy))
        return out

    for (p, p2), img in n.fold_pairs:
        for q in (p, p2):
            if fold_point(q) != {img}:
                fail(f"{q} folds to {fold_point(q)}, text says {img}")
    odd = sorted(p for p in passable if p[0] % 2 or p[1] % 2)
    for p in odd:
        imgs = fold_point(p)
        if len(imgs) != 1 or len(squares_at(next(iter(imgs)), set(tile))) != 1:
            fail(f"odd point {p} does not fold to a single 90-degree corner of S")
    ok(
        f"C7 R = S and its mirror images in x={mx}, y={my}; letters fold; P,(0,4) -> {n.fold_pairs[0][1]}; "
        f"Q,(-2,2) -> {n.fold_pairs[1][1]}; odd points -> 90-degree corners of S"
    )

    # C8 lattice remark: the odd points, the symmetry, P sees itself
    if sorted(n.odd_listed) != odd:
        fail(f"listed odd wall points {n.odd_listed} != odd passable points {odd}")
    nontrivial = []
    for ex in (1, -1):
        for ey in (1, -1):
            for sw in (False, True):
                for tx in range(-12, 13):
                    for ty in range(-12, 13):

                        def f(
                            p: Point,
                            ex: int = ex,
                            ey: int = ey,
                            sw: bool = sw,
                            tx: int = tx,
                            ty: int = ty,
                        ) -> Point:
                            u, v = (p[1], p[0]) if sw else p
                            return (ex * u + tx, ey * v + ty)

                        if {f(p) for p in cs} == cs and any(f(p) != p for p in cs):
                            nontrivial.append(f)
    if len(nontrivial) != 1:
        fail(f"R has {len(nontrivial)} nontrivial symmetries")
    sym = nontrivial[0]
    c = n.sym_c
    if any(sym(p) != (c - p[1], c - p[0]) for p in cs):
        fail(f"the symmetry is not the reflection in x+y={c}")
    if sym(n.P) != n.Q or any(sym(p) == p for p in odd):
        fail("the symmetry does not swap P and Q, or fixes an odd point")
    c0 = n.self_vis
    if c0[0] != n.P[0] or c0 == n.P:
        fail(f"{c0} is not on the line x=0 through P")
    step = 1 if c0[1] > n.P[1] else -1
    g = n.P
    while True:  # walk along x=0 to the first grid point where the ray turns back
        g = (g[0], g[1] + step)
        if g in cs:
            fail(f"the ray from P along x=0 is absorbed at {g}")
        ahead = [(g[0] - 1, g[1] if step > 0 else g[1] - 1), (g[0], g[1] if step > 0 else g[1] - 1)]
        if not any(a in room for a in ahead):
            break
    if g != c0 or trace(room, cs, n.P, 0, step, n.P, 2) != "hit":
        fail(f"the ray from P along x=0 turns back at {g}, text says {c0}, or does not return to P")
    ok(
        f"C8 odd wall points {odd}; only symmetry: reflection in x+y={c}, swaps P and Q, fixes none; "
        f"P sees itself via {n.self_vis}"
    )

    # C9 ray trace
    r = n.radius
    dirs = [
        (a, b)
        for a in range(-r, r + 1)
        for b in range(-r, r + 1)
        if (a, b) != (0, 0) and gcd(a, b) == 1
    ]
    if len(dirs) != n.ndirs:
        fail(f"{len(dirs)} primitive directions, text says {n.ndirs}")
    ends = [trace(room, cs, n.P, a, b, n.Q, n.bounces) for a, b in dirs]
    hits_c = [trace(room, cs, n.P, a, b, n.control, n.bounces) for a, b in dirs].count(
        "hit"
    )
    if ends.count("hit"):
        fail(f"{ends.count('hit')} rays from P reach Q")
    if hits_c == 0:
        fail(f"control: no ray from P reaches {n.control}")
    ok(
        f"C9 {len(dirs)} directions, up to {n.bounces} reflections: 0 reach Q ({ends.count('corner')} end in a "
        f"corner, {ends.count('open')} still running); {hits_c} reach {n.control}"
    )
    print("ALL PASS")


if __name__ == "__main__":
    main()
