"""Bumpless pipe dreams, pipe dreams, and the Gao-Huang map phi (arXiv 2108.11438, Def. 3.1, 3.3).

Conventions (Gao-Huang): n x n grid, rows 1..n top to bottom, columns 1..n.  Pipe c enters the bottom of
column c and exits the right side of row pi(c).  A pipe is a list of positions P[0..L]: P[0] = (n+1, c) is
below the grid, P[L] = (pi(c), n+1) is right of the grid, each step is U (row-1) or R (col+1); the cells
visited are P[1..L-1].
"""

from __future__ import annotations

from functools import cache

Cell = tuple[int, int]
Path = list[Cell]


# ---------------------------------------------------------------- ASMs and BPDs


def asms(n: int):
    """All n x n alternating sign matrices, rows built top to bottom with column partial sums."""

    def rows(col_sums: tuple[int, ...], k: int, acc: list):
        if k == n:
            if all(s == 1 for s in col_sums):
                yield [r[:] for r in acc]
            return

        # build a row: entries in {-1,0,1}, nonzero entries alternate starting and ending with +1,
        # partial column sums stay in {0,1}
        def build(j: int, row: list, last: int):
            if j == n:
                if last == 1:  # row sum 1
                    yield row[:]
                return
            for v in (0, 1, -1):
                if v == 1 and last == 1:
                    continue
                if v == -1 and last != 1:
                    continue
                s = col_sums[j] + v
                if s < 0 or s > 1:
                    continue
                row.append(v)
                yield from build(j + 1, row, v if v != 0 else last)
                row.pop()

        for row in build(0, [], -1):
            ns = tuple(col_sums[j] + row[j] for j in range(n))
            acc.append(row)
            yield from rows(ns, k + 1, acc)
            acc.pop()

    yield from rows(tuple([0] * n), 0, [])


def asm_to_pipes(A: list[list[int]]) -> dict[int, Path] | None:
    """Trace the BPD of an ASM (1 = r-tile, -1 = j-tile).  Returns pipes by label, or None if not reduced."""
    n = len(A)

    # bottom edge of cell (i,j) (1-based) carries a pipe iff 1 - sum_{k>i} A[k][j] = 1
    def bottom(i: int, j: int) -> int:
        return 1 - sum(A[k - 1][j - 1] for k in range(i + 1, n + 1))

    def left(i: int, j: int) -> int:
        return sum(A[i - 1][l - 1] for l in range(1, j))

    pipes: dict[int, Path] = {}
    for c in range(1, n + 1):
        pos = (n + 1, c)
        path = [pos]
        d = "U"
        while True:
            i, j = pos
            nxt = (i - 1, j) if d == "U" else (i, j + 1)
            path.append(nxt)
            if nxt[1] == n + 1:
                break
            i, j = nxt
            a = A[i - 1][j - 1]
            if a == 1:  # r-tile: from below to right
                assert d == "U"
                d = "R"
            elif a == -1:  # j-tile: from left to up
                assert d == "R"
                d = "U"
            # a == 0: straight through (vertical, horizontal or cross)
            pos = nxt
        pipes[c] = path
    if not reduced(pipes):
        return None
    return pipes


def perm_of(pipes: dict[int, Path]) -> tuple[int, ...]:
    """pi as a tuple: pi[c-1] = exit row of pipe c."""
    return tuple(pipes[c][-1][0] for c in sorted(pipes))


def cells_of(path: Path) -> list[Cell]:
    return path[1:-1]


def tile_map(pipes: dict[int, Path]) -> dict[Cell, list[tuple[int, str, str]]]:
    """cell -> list of (pipe, in-dir, out-dir)."""
    T: dict[Cell, list[tuple[int, str, str]]] = {}
    for c, P in pipes.items():
        for k in range(1, len(P) - 1):
            a, b, d = P[k - 1], P[k], P[k + 1]
            din = "U" if a[1] == b[1] else "R"
            dout = "U" if d[1] == b[1] else "R"
            T.setdefault(b, []).append((c, din, dout))
    return T


def check_valid(pipes: dict[int, Path], n: int) -> None:
    T = tile_map(pipes)
    for cell, lst in T.items():
        assert 1 <= cell[0] <= n and 1 <= cell[1] <= n, ("outside", cell)
        if len(lst) == 2:
            ds = sorted((x[1], x[2]) for x in lst)
            assert ds == [("R", "R"), ("U", "U")], ("bump or overlap", cell, lst)
        assert len(lst) <= 2, ("triple", cell)
    for c, P in pipes.items():
        for k in range(len(P) - 1):
            a, b = P[k], P[k + 1]
            assert (b[0] == a[0] - 1 and b[1] == a[1]) or (
                b[0] == a[0] and b[1] == a[1] + 1
            ), ("bad step", c, a, b)


def reduced(pipes: dict[int, Path]) -> bool:
    T = tile_map(pipes)
    seen = set()
    for cell, lst in T.items():
        if len(lst) == 2:
            key = tuple(sorted((lst[0][0], lst[1][0])))
            if key in seen:
                return False
            seen.add(key)
    return True


def blanks(pipes: dict[int, Path], n: int) -> list[Cell]:
    T = tile_map(pipes)
    return [(i, j) for i in range(1, n + 1) for j in range(1, n + 1) if (i, j) not in T]


def tiles_key(pipes: dict[int, Path]) -> tuple:
    return tuple(sorted((c, tuple(P)) for c, P in pipes.items()))


def transpose(pipes: dict[int, Path]) -> dict[int, Path]:
    """Transpose: cell (i,j) -> (j,i); a pipe from column c to row r becomes a pipe from column r to row c."""
    out: dict[int, Path] = {}
    for c, P in pipes.items():
        Q = [
            (b, a) for (a, b) in reversed(P)
        ]  # starts at (n+1, r)... reversed and swapped
        out[Q[0][1]] = Q
    return out


# ---------------------------------------------------------------- path surgery


def reroute(P: Path, A: Cell, B: Cell, order: str) -> Path:
    """Replace the subpath of P from cell A to cell B (B weakly NE of A) by the monotone route with all
    moves of the first kind in `order` first ('UR': up then right, 'RU': right then up)."""
    ia, ib = P.index(A), P.index(B)
    assert ia < ib
    (ra, ca), (rb, cb) = A, B
    mid: Path = [A]
    r, c = A
    for d in order:
        if d == "U":
            while r > rb:
                r -= 1
                mid.append((r, c))
        else:
            while c < cb:
                c += 1
                mid.append((r, c))
    assert mid[-1] == B
    return P[:ia] + mid + P[ib + 1 :]


def pipe_at(T, cell: Cell) -> list[tuple[int, str, str]]:
    return T.get(cell, [])


def column_shift(pipes: Dict[int, Path], n: int, x: int, y: int):
    """Gao-Huang column move at the marked blank (x, y) with (x, y+1) not blank (Pang Def 3.2.1).
    Returns (new pipes, x', final) where final is True for the uncrossing step (p = y+1)."""
    pipes = {c: list(P) for c, P in pipes.items()}
    T = tile_map(pipes)
    assert (x, y) not in T and (x, y + 1) in T
    lst = T[(x, y + 1)]
    assert len(lst) == 1 and lst[0][1] == 'U', ("unexpected tile right of blank", (x, y + 1), lst)
    p = lst[0][0]
    if p != y + 1:
        P = pipes[p]
        x2 = max(cell[0] for cell in P[1:-1] if cell[1] == y + 1)
        assert x2 > x and (x2, y) in P
        top = x2
    else:
        Py, Py1 = pipes[y], pipes[y + 1]
        x2 = next(cell[0] for cell in Py[1:-1] if cell[1] == y + 1)
        assert x2 > x and (x2, y + 1) in Py1
    for z in range(x + 1, x2):
        for (q, din, dout) in T.get((z, y), []):
            if din == 'U' and dout == 'R':
                Q = pipes[q]
                z2 = max(cell[0] for cell in Q[1:-1] if cell[1] == y)
                assert x < z < z2 < x2, ("q j-tile outside rectangle", q, z, z2, x2)
                pipes[q] = reroute(Q, (z2, y), (z, y + 1), 'RU')
    if p != y + 1:
        pipes[p] = reroute(pipes[p], (x2, y), (x, y + 1), 'UR')
        check_valid(pipes, n)
        return pipes, x2, False
    Py, Py1 = pipes[y], pipes[y + 1]
    iy = Py.index((x2, y))
    i1 = Py1.index((x, y + 1))
    new_y = Py[:iy + 1] + [(k, y) for k in range(x2 - 1, x - 1, -1)] + Py1[i1:]
    j1 = Py1.index((x2, y + 1))
    jy = Py.index((x2, y + 1))
    new_y1 = Py1[:j1 + 1] + Py[jy + 1:]
    pipes[y], pipes[y + 1] = new_y, new_y1
    check_valid(pipes, n)
    return pipes, x2, True


def nabla(pipes: Dict[int, Path], n: int):
    """One Gao-Huang step.  Returns (new pipes, (a, r))."""
    bl = set(blanks(pipes, n))
    assert bl, "identity"
    r = min(i for i, _ in bl)
    x, y = r, max(j for i, j in bl if i == r)
    while True:
        while (x, y + 1) in bl:
            y += 1
        pipes, x2, final = column_shift(pipes, n, x, y)
        if final:
            assert reduced(pipes)
            return pipes, (y, r)
        bl = set(blanks(pipes, n))
        assert (x2, y + 1) in bl
        x, y = x2, y + 1


def nabla_fpf(pipes: Dict[int, Path], n: int, rmode: str = 'pang'):
    """Pang Def 5.2.2 on a symmetric BPD.  Returns (new pipes, (a, r))."""
    bl = set(blanks(pipes, n))
    off = [(i, j) for i, j in bl if i != j]
    assert off, "no off-diagonal blank"
    x0 = min(i for i, _ in off)
    x, y = x0, max(j for i, j in off if i == x0)
    r = 1 + (x - 1) // 2 if rmode == 'pang' else x
    while True:
        while (x, y + 1) in bl:
            if x != y + 1:
                y += 1
            else:
                x, y = x - 1, y + 1
                assert (x, y) in bl
        T = tile_map(pipes)
        p = T[(x, y + 1)][0][0]
        B1, x1, f1 = column_shift(pipes, n, x, y)
        B1t = transpose(B1)
        B2, x2, f2 = column_shift(B1t, n, x, y)
        pipes = transpose(B2)
        if p == y + 1:
            assert f1 and f2, ("final flags", f1, f2)
            assert tiles_key(transpose(pipes)) == tiles_key(pipes), "not symmetric after final"
            return pipes, (y, r)
        assert not f1 and not f2
        assert tiles_key(transpose(pipes)) == tiles_key(pipes), "not symmetric"
        bl = set(blanks(pipes, n))
        x, y = x2, y + 1
        assert (x, y) in bl, ("mark not blank", x, y)


def psi(pipes: Dict[int, Path], n: int, rmode: str = 'pang'):
    out = []
    cur = pipes
    while any(i != j for i, j in blanks(cur, n)):
        cur, (a, r) = nabla_fpf(cur, n, rmode)
        out.append((a, r))
    return out, cur


def phi(pipes: dict[int, Path], n: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    a: list[int] = []
    rr: list[int] = []
    cur = pipes
    while blanks(cur, n):
        cur, (ai, ri) = nabla(cur, n)
        a.append(ai)
        rr.append(ri)
    return tuple(a), tuple(rr)


# ---------------------------------------------------------------- pipe dreams / compatible sequences


def length(w: tuple[int, ...]) -> int:
    return sum(1 for i in range(len(w)) for j in range(i + 1, len(w)) if w[i] > w[j])


def reduced_words(w: tuple[int, ...]) -> list[tuple[int, ...]]:
    """Words a1..al with w = s_{a1} s_{a2} ... s_{al} as products of functions (w(c) = position convention:
    s_a w swaps the VALUES a, a+1)."""

    @cache
    def rec(w):
        if length(w) == 0:
            return [()]
        out = []
        for a in range(1, len(w)):
            # left descent: s_a w shorter iff a+1 appears before a in one-line notation of w
            if w.index(a + 1) < w.index(a):
                v = tuple(a + 1 if t == a else a if t == a + 1 else t for t in w)
                out += [(a,) + rest for rest in rec(v)]
        return out

    return rec(tuple(w))


def compatible_sequences(w: tuple[int, ...]):
    out = []
    for a in reduced_words(w):
        l = len(a)

        def rec(k: int, prev: int, acc: list):
            if k == l:
                out.append((a, tuple(acc)))
                return
            lo = prev if k == 0 or a[k - 1] >= a[k] else prev + 1
            if k == 0:
                lo = 1
            for r in range(lo, a[k] + 1):
                acc.append(r)
                rec(k + 1, r, acc)
                acc.pop()

        rec(0, 1, [])
    return out


def cs_to_crosses(a, r) -> frozenset:
    return frozenset((ri, ai - ri + 1) for ai, ri in zip(a, r))
