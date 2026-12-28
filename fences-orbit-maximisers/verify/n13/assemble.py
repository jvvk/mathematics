"""g(13): maximum of f over ALL multisets of connected components with sizes summing to 13, exactly.
Sizes 1..11: conn_top_k.txt (40 best connected posets by f, from the exhaustive genposetg run). Anything outside the list
is represented by an OTHER item with f = the 40th value and no symmetry penalty: an upper bound, so nothing is lost.
Sizes 12, 13: bound B[k]; any connected k-poset with f >= B[k] would be in top12.txt/top13.txt (grow.cpp).
f(sum) = n!/prod k_i! * prod f(C_i) / prod (multiplicity)!   (Lemma 3 of the note)."""
import sys
from fractions import Fraction as Fr
from math import factorial as F
from pathlib import Path
HERE = Path(__file__).resolve().parent; D = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE
N = 13; TARGET = 54954900
items = []                                    # (size, f, label, isother)
for k in range(1, 12):
    rows = [l.split() for l in (D / f"conn_top_{k}.txt").read_text().splitlines() if l.strip()]
    fs = [int(r[1]) // int(r[2]) for r in rows]
    assert all(int(r[1]) % int(r[2]) == 0 and int(r[0]) == k for r in rows) and fs == sorted(fs, reverse=True)
    items += [(k, f, r[3], False) for f, r in zip(fs, rows)]
    if len(rows) == 40:
        items.append((k, fs[-1], f"OTHER{k}", True))
for k, T in ((12, 4227300), (13, TARGET)):
    lines = (HERE / f"top{k}.txt").read_text().splitlines()
    assert lines[0].startswith("TOTAL") and f"T={T} " in (HERE / f"log{k}.txt").read_text()
    best = max(int(l.split("f=")[1].split()[0]) for l in lines[1:])
    print(f"connected, {k} points: {lines[0]} with e >= {T}; largest f among them {best}")
    assert best < T
    items.append((k, T - 1, f"OTHER{k}", True))   # every connected k-poset has f <= T-1
items.sort(key=lambda t: (t[0], t[1]), reverse=True)
w = [Fr(f, F(k)) for k, f, _, _ in items]
# best[r]: largest density with total size r, ignoring penalties (for pruning)
top = {k: max(x for x, it in zip(w, items) if it[0] == k) for k in range(1, 14)}
ub = [Fr(1)] + [Fr(0)] * N
for r in range(1, N + 1):
    ub[r] = max(top[k] * ub[r - k] for k in range(1, r + 1))
sols = []; keep = Fr(int(TARGET * 0.95), F(N)); nodes = 0
def go(i, r, dens, sel):
    global nodes; nodes += 1
    if r == 0:
        sols.append((dens * F(N), tuple(sel))); return
    if i == len(items) or dens * ub[r] < keep: return
    k, f, lab, oth = items[i]
    c = 0; d = dens
    while c * k <= r:
        go(i + 1, r - c * k, d, sel + [(lab, k, f)] * c)
        c += 1; d = d * w[i] / (1 if oth else c)
sys.setrecursionlimit(10000)
go(0, N, Fr(1), [])
sols.sort(key=lambda t: t[0], reverse=True)
print("nodes", nodes, "combinations within 5% of target:", len(sols))
for v, s in sols[:6]: print(v, s)
mx = sols[0][0]; win = [s for v, s in sols if v == mx]
ok = mx == TARGET and not any(l.startswith("OTHER") for s in win for l, _, _ in s)
print("maximisers:", len(win)); print("ALL PASS" if ok else "FAILED"); sys.exit(0 if ok else 1)
