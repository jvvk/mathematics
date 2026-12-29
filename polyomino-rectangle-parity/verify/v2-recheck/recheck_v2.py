"""Independent recheck of version 2 (shares no code with ../v2-codex).

1. Every tiling in ../tilings is checked by claude_check_tiling.py (own enumeration of hole-free n-ominoes).
2. Theorem 2's width lists: the divisors w <= sqrt(area) are exactly the tiled widths plus the excluded ones; the
   excluded ones are below the largest narrow bounding-box side (side.c) or are 6 x 1872 at n = 9 (band6.py).
3. Corollary 1: side.c gives the unfiltered side sums 204546 (n = 12, w = 6), 2764159 (n = 14, w = 7), 190643
   (n = 12, w = 12), each against 2L.
4. Mutants, each must be rejected: three corrupted tilings, band6.py without the divisibility filter or with
   modulus 9, and side.c built with MUT_SIDE (a + b counted even when the piece cannot touch both sides).
Usage: python3 recheck_v2.py        (about 1 minute; needs a C compiler)
"""
import math, re, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
TIL = HERE.parent / "tilings"
AREA = {9: 9 * 1248, 11: 11 * 16094, 12: 12 * 58937, 14: 14 * 805475}

def run(*a, ok=True, limit=300):
    r = subprocess.run([str(x) for x in a], text=True, capture_output=True, timeout=limit)
    if ok and r.returncode: sys.exit(f"FAIL: {a} exited {r.returncode}\n{r.stdout}{r.stderr}")
    return r

def widths(A): return [w for w in range(1, math.isqrt(A) + 1) if A % w == 0]

tmp = Path(tempfile.mkdtemp(prefix="recheck-v2-"))
side, mut = tmp / "side", tmp / "side_mut"
run("cc", "-O2", "-o", side, HERE / "side.c"); run("cc", "-O2", "-DMUT_SIDE", "-o", mut, HERE / "side.c")
def side_run(exe, n, w):
    out = run(exe, n, w).stdout
    m = re.search(r"max_narrow_side=(\d+) nofit=(\d+) side_sum=(\d+)", out)
    return int(m[1]), int(m[2]), int(m[3])

# 1. tilings
tiled = {9: set(), 11: set()}
for f in sorted(TIL.glob("*.txt")):
    n, w, h = map(int, re.fullmatch(r"(\d+)-(\d+)x(\d+)\.txt", f.name).groups())
    out = run(sys.executable, "-B", HERE / "claude_check_tiling.py", f, n).stdout
    assert f"{h} x {w}," in out and "OK:" in out, f.name
    assert w * h == AREA[n] and w <= h; tiled[n].add(w)
    print(f"tiling {f.name}: OK")
assert len(tiled[9]) == 19 and len(tiled[11]) == 6

# 2. widths
narrow9 = side_run(side, 9, 6)[0]; narrow11 = side_run(side, 11, 2)[0]
assert (narrow9, narrow11) == (5, 6)
for n, narrow, extra in ((9, narrow9, {6}), (11, narrow11, set())):
    ws = set(widths(AREA[n])); small = {w for w in ws if w < narrow}
    assert ws == tiled[n] | small | extra and not (tiled[n] & (small | extra)), n
    assert min(tiled[n]) == {9: 8, 11: 11}[n]
    print(f"n={n}: widths {sorted(ws)}; tiled {len(tiled[n])}; too narrow {sorted(small)}; side count {sorted(extra)}")
b = run(sys.executable, "-B", HERE / "band6.py").stdout
assert "sum 3725 needed 3744" in b and "OK" in b; print("n=9, 6 x 1872:", b.strip().splitlines()[-1])

# 3. corollary
need = lambda n, w: 2 * AREA[n] // w
n12 = side_run(side, 12, 6); n14 = side_run(side, 14, 7); n12w = side_run(side, 12, 12)
assert n12[0] == 6 and n12[1] == 0 and n12[2] == 204546 < need(12, 6) == 235748
assert n14[1] == 0 and n14[2] == 2764159 < need(14, 7) == 3221900
assert n12w[2] == 190643 and n12w[2] >= need(12, 12)
assert widths(AREA[12]) == [1, 2, 3, 4, 6, 12]
print("n=12: only 12 x 58937 left; n=14: 7 x 1610950 excluded")

# 4. mutants
killed = 0
rows = [l.split() for l in open(TIL / "9-104x108.txt") if l.strip()]
def corrupt(name, g):
    global killed
    p = tmp / name; p.write_text("\n".join(" ".join(r) for r in g) + "\n")
    r = run(sys.executable, "-B", HERE / "claude_check_tiling.py", p, 9, ok=False)
    assert r.returncode != 0, f"mutant {name} survived"; killed += 1; print(f"mutant {name}: rejected")
g = [r[:] for r in rows]; i, j = next((i, j) for i in range(len(g)) for j in range(len(g[0]) - 1) if g[i][j] != g[i][j + 1])
g[i][j] = g[i][j + 1]; corrupt("relabel", g)                         # a cell moves to a neighbouring piece
g = [r[:] for r in rows]; g[0][0], g[-1][-1] = g[-1][-1], g[0][0]; corrupt("swap", g)
corrupt("droprow", [r[:] for r in rows[:-1]])
for m in ("nofilter", "mod9"):
    r = run(sys.executable, "-B", HERE / "band6.py", "--mutant", m, ok=False)
    assert "sum 3725 " not in r.stdout, f"band6 mutant {m} survived"; killed += 1; print(f"mutant band6 {m}: rejected")
assert side_run(mut, 12, 6)[2] != 204546, "side mutant survived"; killed += 1; print("mutant side.c MUT_SIDE: rejected")
shutil.rmtree(tmp)
print(f"PASS: 25 tilings, width lists, 6 x 1872, n = 12 and 14 side counts; {killed}/6 mutants rejected")
