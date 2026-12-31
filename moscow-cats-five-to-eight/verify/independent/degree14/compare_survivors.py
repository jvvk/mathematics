"""Compare Claude's enumeration survivors (polys_le13, polys14; coefficients ascending) with Codex's
degree14/allpass, polynomial by polynomial. Run from this folder."""
import ast
import sys
from collections import Counter

def load_claude() -> Counter:
    c: Counter = Counter()
    for f in ("polys_le13", "polys14"):
        for line in open(f):
            c[tuple(map(int, line.split()))] += 1
    return c

def load_codex() -> Counter:
    c: Counter = Counter()
    for line in open("../../degree14/allpass"):
        c[tuple(ast.literal_eval(line.split(" ", 1)[1]))] += 1
    return c

mine, ref = load_claude(), load_codex()
by_deg = Counter(len(p) - 1 for p in mine.elements())
print("Claude survivors by degree:", dict(sorted(by_deg.items())), "total", sum(mine.values()))
print("Codex allpass total", sum(ref.values()))
print("IDENTICAL" if mine == ref else f"DIFFER: only Claude {sum((mine-ref).values())}, only Codex {sum((ref-mine).values())}")
sys.exit(0 if mine == ref else 1)
