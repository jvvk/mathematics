"""P3 structure checks used by the inverse: (a) after the first move no mark lies in row x0; (b) a mark on the
superdiagonal (y, y+1) that is not the start arose from a hop; (c) otherwise the blank created by the previous move is
the leftmost blank of the contiguous blank block in its row ending at the current mark.  Also O1-O3 on pops."""
import sys
from collections import Counter
from gh import asm_to_pipes, perm_of, blanks, column_shift, transpose
from symasm import sym_asms
from probe_overlap_lib import is_fpf
n = int(sys.argv[1]); S = Counter()
for A in sym_asms(n):
    P = asm_to_pipes(A)
    if P is None or not is_fpf(perm_of(P)): continue
    cur = P; pops = []
    while True:
        bl = set(blanks(cur, n)); off = [(i, j) for i, j in bl if i != j]
        if not off: break
        x0 = min(i for i, _ in off); x, y = x0, max(j for i, j in off if i == x0)
        created = None; first = True
        while True:
            hopped = False
            while (x, y+1) in bl:
                if x != y+1: y += 1
                else: x, y = x-1, y+1; hopped = True
            if not first:
                S['a row>x0' if x > x0 else 'a FAIL'] += 1
                # backward rule: walk back from (x, y) to the blank created by the previous move
                bx, by = x, y
                while True:
                    L = by
                    while (bx, L-1) in bl and not (bx < by and L-1 == bx): L -= 1
                    if bx < by and L == bx + 1 and (bx+1, bx+1) in bl:
                        bx, by = bx+1, bx; S['hop undone'] += 1; continue
                    break
                S['c backward ok' if (bx, L) == created else 'c FAIL'] += 1
            B1, x1, f1 = column_shift(cur, n, x, y)
            B2, _, _ = column_shift(transpose(B1), n, x, y)
            cur = transpose(B2)
            if f1: pops.append((y, (x0 + 1) // 2)); break
            bl = set(blanks(cur, n)); created = (x1, y+1); x, y = x1, y+1; first = False
    a = [p[0] for p in pops]; r = [p[1] for p in pops]
    S['O1' if all(r[i] <= r[i+1] for i in range(len(r)-1)) else 'O1 FAIL'] += 1
    S['O2' if all(r[i] != r[i+1] or a[i+1] < a[i] for i in range(len(r)-1)) else 'O2 FAIL'] += 1
    S['O3' if all(a[i] >= 2*r[i] for i in range(len(a))) else 'O3 FAIL'] += 1
print(n, dict(sorted(S.items())))
if any('FAIL' in k for k in S):
    sys.exit(1)
