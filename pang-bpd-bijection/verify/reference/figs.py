"""Generate the TikZ figures of the paper from the reference implementation (gh.py).
Usage: python3 verify/reference/figs.py  (writes paper/fig_*.tex)"""
import os
import sys
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
OUT = os.path.join(HERE, '..', '..', 'paper')
from gh import asm_to_pipes, blanks, column_shift, perm_of, reduced, tile_map, transpose  # noqa: E402
from probe_overlap_lib import is_fpf, tile  # noqa: E402
from symasm import sym_asms  # noqa: E402

N = 6
Z = (3, 6, 1, 5, 4, 2)


def grid(P):
    T = tile_map(P)
    return {(i, j): tile(T, (i, j)) for i in range(1, N + 1) for j in range(1, N + 1)}


def tikz_grid(G, ox=0.0, oy=0.0, s=0.5, marks=(), path=None, shade=()):
    """Tiles of grid G as TikZ commands; cell (i, j) at column j, row i from the top."""
    out = []
    def c(i, j):  # centre of cell
        return (ox + (j - 0.5) * s, oy + (N - i + 0.5) * s)
    for (i, j) in shade:
        x, y = c(i, j)
        out.append(f"\\fill[black!12] ({x - s/2:.3f},{y - s/2:.3f}) rectangle ({x + s/2:.3f},{y + s/2:.3f});")
    for i in range(1, N + 1):
        x, y = c(i, i)
        out.append(f"\\draw[black!25, dashed] ({x - s/2:.3f},{y + s/2:.3f}) -- ({x + s/2:.3f},{y - s/2:.3f});")
    out.append(f"\\draw[black!30] ({ox:.3f},{oy:.3f}) grid[step={s}] ({ox + N*s:.3f},{oy + N*s:.3f});")
    h = s / 2
    for (i, j), t in G.items():
        x, y = c(i, j)
        seg = []
        if t in "|+":
            seg.append(f"({x:.3f},{y - h:.3f}) -- ({x:.3f},{y + h:.3f})")
        if t in "-+":
            seg.append(f"({x - h:.3f},{y:.3f}) -- ({x + h:.3f},{y:.3f})")
        if t == "r":
            seg.append(f"({x:.3f},{y - h:.3f}) to[out=90,in=180] ({x + h:.3f},{y:.3f})")
        if t == "j":
            seg.append(f"({x - h:.3f},{y:.3f}) to[out=0,in=-90] ({x:.3f},{y + h:.3f})")
        for sg in seg:
            out.append(f"\\draw[pipe] {sg};")
    for k, (i, j) in enumerate(marks):
        x, y = c(i, j)
        out.append(f"\\node[markc] at ({x:.3f},{y:.3f}) {{}};")
    if path:
        pts = " -- ".join(f"({c(i, j)[0]:.3f},{c(i, j)[1]:.3f})" for i, j in path)
        out.append(f"\\draw[markpath] {pts};")
    for j in range(1, N + 1):
        out.append(f"\\node[font=\\tiny] at ({ox + (j - 0.5)*s:.3f},{oy - 0.22:.3f}) {{{j}}};")
    return out


def trace_step(P):
    """One step of Pang's nabla^fpf with the mark positions; returns (P', pop, marks, shifts)."""
    bl = set(blanks(P, N))
    off = [(i, j) for i, j in bl if i != j]
    x0 = min(i for i, _ in off)
    x, y = x0, max(j for i, j in off if i == x0)
    r = 1 + (x0 - 1) // 2
    marks, shifts = [(x, y)], []
    while True:
        while (x, y + 1) in bl:
            x, y = (x, y + 1) if x != y + 1 else (x - 1, y + 1)
            marks.append((x, y))
        B1, x1, f1 = column_shift(P, N, x, y)
        P = transpose(column_shift(transpose(B1), N, x, y)[0])
        shifts.append((x, y, x1, f1))
        if f1:
            return P, (y, r), marks, shifts
        bl = set(blanks(P, N))
        x, y = x1, y + 1
        marks.append((x, y))


def main() -> None:
    bpds = []
    for A in sym_asms(N):
        P = asm_to_pipes(A)
        if P is not None and perm_of(P) == Z and reduced(P):
            bpds.append(P)
    bpds.sort(key=lambda P: sorted(blanks(P, N)))
    # Figure 1: the three BPDs and their images
    lines = []
    log = []
    for k, P in enumerate(bpds):
        ox = k * 4.2
        G = grid(P)
        cur, pops = P, []
        while any(i != j for i, j in blanks(cur, N)):
            cur, pop, _, _ = trace_step(cur)
            pops.append(pop)
        cells = sorted((a - r + 1, r) for a, r in pops)
        lines += tikz_grid(G, ox=ox, oy=2.4)
        lines.append(f"\\node[font=\\small] at ({ox + 1.5:.3f},5.75) {{$B_{k + 1}$}};")
        # the image as cells of a staircase (rows 2..6, columns 1..5)
        s = 0.42
        for i in range(2, N + 1):
            for j in range(1, i):
                x = ox + 0.4 + (j - 1) * s
                y = 1.8 - (i - 1) * s
                fill = "black!70" if (i, j) in cells else "white"
                lines.append(f"\\draw[black!40, fill={fill}] ({x:.3f},{y:.3f}) rectangle ({x + s:.3f},{y + s:.3f});")
        lines.append(f"\\node[font=\\scriptsize, align=center] at ({ox + 1.5:.3f},-0.75) "
                     f"{{pops {', '.join(f'({a},{r})' for a, r in pops)}}};")
        log.append((k + 1, pops, cells))
    with open(os.path.join(OUT, "fig_example.tex"), "w") as f:
        f.write("\n".join(lines) + "\n")
    # Figure 2: the first step on B_1, marks and result
    P = bpds[0]
    P2, pop, marks, shifts = trace_step(P)
    lines = tikz_grid(grid(P), ox=0, oy=0, marks=marks, path=marks)
    lines.append("\\node[font=\\small] at (1.5,3.35) {$B_1$};")
    lines += tikz_grid(grid(P2), ox=4.6, oy=0)
    lines.append("\\node[font=\\small] at (6.1,3.35) {$\\nabla^{\\mathrm{fpf}} B_1$};")
    lines.append("\\draw[-{Stealth}, thick] (3.3,1.5) -- (4.3,1.5);")
    with open(os.path.join(OUT, "fig_step.tex"), "w") as f:
        f.write("\n".join(lines) + "\n")
    for k, pops, cells in log:
        print("B", k, "pops", pops, "psi", cells)
    print("step on B1: marks", marks, "shifts", shifts, "pop", pop)


if __name__ == "__main__":
    main()
