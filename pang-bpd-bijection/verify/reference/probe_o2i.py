"""Local invariant for the Lean O2 proof, checked at every step-2 mark moment (X, Y) with grid C:
 U  C = B' on {z >= X, w > Y} and on {w = Y, z > X}
 A  some run (c, lo, hi) has lo <= X <= hi and Y < c
 C  every run with lo <= X < hi and c <= Y has X < Y
Usage: python3 probe_o2i.py n"""
import sys
from collections import Counter
from gh import asm_to_pipes, blanks, column_shift, perm_of, tile_map, transpose
from probe_overlap_lib import is_fpf, tile
from symasm import sym_asms

n = int(sys.argv[1])
S: Counter = Counter()
EX: dict = {}


def note(k, ex=None):
    S[k] += 1
    EX.setdefault(k, ex)


def run_step(cur):
    """Returns (result, x0, events, states); states = [(grid, X, Y)] at every mark moment."""
    bl = set(blanks(cur, n))
    off = [(i, j) for i, j in bl if i != j]
    x0 = min(i for i, _ in off)
    x, y = x0, max(j for i, j in off if i == x0)
    ev, st = [], [(cur, x, y)]
    while True:
        while (x, y + 1) in bl:
            if x == y + 1:
                x, y = x - 1, y + 1
            else:
                y = y + 1
            st.append((cur, x, y))
        B1, x1, f1 = column_shift(cur, n, x, y)
        cur = transpose(column_shift(transpose(B1), n, x, y)[0])
        ev.append(("shift", x, y, x1, f1))
        if f1:
            return cur, x0, ev, st
        bl = set(blanks(cur, n))
        x, y = x1, y + 1
        st.append((cur, x, y))


def runs_of(ev):
    return [(Y, X, n if f else x1) for k, X, Y, x1, f in ev]


for A in sym_asms(n):
    P = asm_to_pipes(A)
    if P is None or not is_fpf(perm_of(P)):
        continue
    cur = P
    while any(i != j for i, j in blanks(cur, n)):
        B1s, x0, ev1, _ = run_step(cur)
        if not any(i != j for i, j in blanks(B1s, n)):
            break
        off2 = [(i, j) for i, j in blanks(B1s, n) if i != j]
        if min(i for i, _ in off2) == x0:
            runs = runs_of(ev1)
            TB = tile_map(B1s)
            _, _, ev2, st2 = run_step(B1s)
            for C, X, Y in st2:
                TC = tile_map(C)
                okU = all(tile(TC, (z, w)) == tile(TB, (z, w)) for z in range(1, n + 1) for w in range(1, n + 1)
                          if (z >= X and w > Y) or (w == Y and z > X))
                note("U ok" if okU else "U FAIL", (runs, X, Y))
                okA = any(lo <= X <= hi and Y < c for c, lo, hi in runs)
                note("A ok" if okA else "A FAIL", (runs, X, Y))
                okC = all(X < Y for c, lo, hi in runs if lo <= X < hi and c <= Y)
                note("C ok" if okC else "C FAIL", (runs, X, Y))
        cur = B1s
for k, v in sorted(S.items()):
    print(v, k, EX.get(k) if "FAIL" in k else "")
if any("FAIL" in k for k in S):
    sys.exit(1)
