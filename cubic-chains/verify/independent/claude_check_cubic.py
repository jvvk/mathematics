"""Independent verifier (Claude) of Codex's cubic chain/necklace certificate (proof.txt), written from the README's
specification only; shares no code with verify.cpp / search.cpp / finite.cpp / construct.cpp.

Checks: the 40 skeletons (finite statement 2), the G, H, B, F series and the one-based rows 385..949 (finite
statement 1), and Lemma 3 of the paper by a full degree count for every 2 <= n <= 472.
Strict format: exactly 68,778 rows; in every update row exactly one -1 (append) and every reversal index legal;
each series must end at its prescribed bound. Requires Python 3.9+ and NumPy.
"""
from __future__ import annotations
import sys
from pathlib import Path
import numpy as np

L, T, N = 240, 1920, 15360
MAXS = 200000
CUBE = np.zeros(MAXS + 1, dtype=bool)
for t in range(1, 60):
    if t**3 <= MAXS: CUBE[t**3] = True

def is_cube(v: int) -> bool:
    return 0 < v <= MAXS and bool(CUBE[v])

def c(u: int, r: int) -> int:
    return (u + 7 - r) // 8

# ---------- skeletons ----------
def children(kind: str, m: int, n: int):
    """Children in table order (increasing r) as list of (start_vertex, finish_vertex) in the parent's labels.
    Parent labels: plain integers for G/H/F; for B, A_x -> 2x, D_y -> 2y+1."""
    out = []
    def bchild(a_size, d_size, amap, dmap, enc):
        # child B(a_size, d_size): balanced A_240 -> D_241; else 240 -> 241 on the larger side
        if a_size == d_size:   return enc(amap(240), 'A'), enc(dmap(241), 'D')
        if a_size == d_size + 1: return enc(amap(240), 'A'), enc(amap(241), 'A')
        if d_size == a_size + 1: return enc(dmap(240), 'D'), enc(dmap(241), 'D')
        raise AssertionError("child sizes differ by more than 1")
    if kind in ("G", "F"):
        plain = lambda v, side: v
        for r in (0, 1, 2):
            s = 6 - r
            out.append(bchild(c(n, r), c(n, s), lambda x, r=r: 8 * x + r, lambda y, s=s: 8 * y + s, plain))
        out.append((8 * 240 + 3, 8 * 241 + 3))      # H child
        out.append((8 * 240 + 7, 8 * 241 + 7))      # G child
    elif kind == "H":
        plain = lambda v, side: v
        for r in (0, 1, 2, 3):
            s = 7 - r
            out.append(bchild(c(n, r), c(n, s), lambda x, r=r: 8 * x + r, lambda y, s=s: 8 * y + s, plain))
    elif kind == "B":
        enc = lambda v, side: 2 * v if side == 'A' else 2 * v + 1
        for r in range(8):
            s = 7 - r
            out.append(bchild(c(m, r), c(n, s), lambda x, r=r: 8 * x + r, lambda y, s=s: 8 * y + s, enc))
    return out

def edge(kind: str, a: int, b: int) -> bool:
    if a == b: return False
    if kind in ("G", "F"): return is_cube(a + b + 2)
    if kind == "H": return is_cube(a + b + 1)
    if kind == "B":
        if (a - b) % 2 == 0: return False
        return is_cube(a // 2 + b // 2 + 1)
    raise ValueError(kind)

def check_skeleton(kind: str, m: int, n: int, row: list[int]) -> str | None:
    ch = children(kind, m, n)
    base = 2 * T if kind == "B" else T
    rep = {}
    pair = {}
    for k, (st, fi) in enumerate(ch):
        a, b = base + 2 * k, base + 2 * k + 1
        rep[a], rep[b] = st, fi
        pair[a], pair[b] = b, a
    if kind == "B":   core = list(range(2 * L, 2 * T))
    elif kind == "F": core = list(range(0, T))
    else:             core = list(range(L, T))
    if sorted(row) != sorted(core + list(rep)): return "not a permutation of core + tokens"
    val = lambda t: rep.get(t, t)
    seq = row + ([row[0]] if kind == "F" else [])
    for i in range(len(seq) - 1):
        x, y = seq[i], seq[i + 1]
        if x in pair and pair[x] == y: continue
        if not edge(kind, val(x), val(y)): return f"bad adjacency at {i}: {x},{y}"
    for t in rep:   # token pairs adjacent
        i = row.index(t)
        nb = [row[i - 1] if i > 0 else None, row[i + 1] if i + 1 < len(row) else None]
        if kind == "F": nb = [row[i - 1], row[(i + 1) % len(row)]]
        if pair[t] not in nb: return f"token {t} not next to its partner"
    if kind in ("G", "H") and (row[0], row[-1]) != (240, 241): return "endpoints"
    if kind == "B":
        want = (480, 483) if m == n else (480, 482)
        if (row[0], row[-1]) != want: return f"endpoints {row[0]},{row[-1]}"
    return None

# ---------- series ----------
def check_listing(kind: str, lst: np.ndarray, labels_lo: int, hi: int, cyc: bool, ends) -> str | None:
    if len(lst) != hi - labels_lo or not np.array_equal(np.sort(lst), np.arange(labels_lo, hi)): return "perm"
    a, b = lst[:-1], lst[1:]
    if cyc: a, b = np.append(a, lst[-1]), np.append(b, lst[0])
    if kind in ("G", "F"): s = a + b + 2
    elif kind == "H":      s = a + b + 1
    else:
        if np.any((a - b) % 2 == 0): return "same side"
        s = a // 2 + b // 2 + 1
    if np.any(s > MAXS) or not np.all(CUBE[s]): return "edge"
    if ends is not None and (int(lst[0]), int(lst[-1])) != ends: return f"ends {lst[0]},{lst[-1]}"
    return None

def run_series(kind, rows, first_hi, last_hi, lo, cyc, ends_of):
    cur = list(rows[0]); hi = first_hi; bad = 0
    err = check_listing(kind, np.array(cur), lo, hi, cyc, ends_of(hi))
    if err: bad += 1; print(kind, hi, err)
    for row in rows[1:]:
        if row.count(-1) != 1: bad += 1; print(kind, hi, "update row without exactly one append"); continue
        for j in row:
            if j == -1: cur.append(hi); hi += 1
            elif 0 <= j < len(cur): cur[j + 1:] = cur[j + 1:][::-1]
            else: bad += 1; print(kind, hi, "illegal reversal index", j); break
        err = check_listing(kind, np.array(cur), lo, hi, cyc, ends_of(hi))
        if err: bad += 1; print(kind, hi, err)
    if hi != last_hi: bad += 1; print(kind, "series ends at", hi, "not", last_hi)
    return bad, hi

def main() -> int:
    path = Path(sys.argv[1])
    lines = path.read_text().splitlines()
    if any(not ln.strip() for ln in lines): print("blank row in certificate"); return 1
    rows = [list(map(int, ln.split())) for ln in lines]
    print("rows", len(rows))
    bad = 0
    if len(rows) != 68778: print("expected 68778 rows"); return 1
    # skeletons: rows 1-16 B (m mod 8 = 0..7: balanced then m = n+1), 17-24 H, 25-32 G, 33-40 F
    k = 0
    for d in range(8):
        for extra in (0, 1):
            m = N + 8 + d; n = m - extra          # indexed by m mod 8 (README)
            e = check_skeleton("B", m, n, rows[k]); k += 1
            if e: bad += 1; print("B skeleton", d, extra, e)
    for kind in ("H", "G", "F"):
        for d in range(8):
            n = N + 8 + d
            e = check_skeleton(kind, n, n, rows[k]); k += 1
            if e: bad += 1; print(kind, "skeleton", d, e)
    print("skeletons checked 40, bad", bad)
    G = rows[40:13481]; H = rows[13481:26922]; B = rows[26922:53803]; ONE = rows[53803:54368]; F = rows[54368:68778]
    b, hi = run_series("G", G, T, N, L, False, lambda hi: (240, 241)); bad += b; print("G up to", hi, "bad", b)
    b, hi = run_series("H", H, T, N, L, False, lambda hi: (240, 241)); bad += b; print("H up to", hi, "bad", b)
    b, hi = run_series("B", B, 2 * T, 2 * N, 2 * L, False, lambda k: (480, 483) if k % 2 == 0 else (480, 482)); bad += b
    print("B up to k =", hi, "bad", b)
    b1 = 0
    if len(ONE) != 949 - 385 + 1: b1 += 1
    for i, row in enumerate(ONE):
        n = 385 + i; arr = np.array(row)
        if not np.array_equal(np.sort(arr), np.arange(1, n + 1)): b1 += 1; continue
        s = arr[:-1] + arr[1:]
        ok = np.all(CUBE[s]) and (n < 473 or is_cube(int(arr[0] + arr[-1])))
        b1 += not ok
    bad += b1; print("one-based 385..949 bad", b1)
    b, hi = run_series("F", F, 950, N - 1, 0, True, lambda hi: None); bad += b; print("F up to", hi, "bad", b)
    # Lemma 3, by a full degree count
    def nbrs(v, n): return [t**3 - v for t in range(1, 80) if 1 <= t**3 - v <= n and t**3 - v != v]
    lemma = True
    for n in range(2, 473):
        deg = [len(nbrs(v, n)) for v in range(1, n + 1)]
        lemma &= min(deg) <= 1                                   # no necklace
        if n <= 384 and not 295 <= n <= 343:
            lemma &= (0 in deg) or deg.count(1) >= 3             # no chain
    for n in range(256, 473): lemma &= nbrs(256, n) == [87]
    for n in range(344, 385): lemma &= nbrs(343, n) == [169] and nbrs(344, n) == [168]
    print("Lemma 3 (degree count, 2 <= n <= 472)", lemma); bad += not lemma
    print("ALL OK" if bad == 0 else f"BAD {bad}")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
