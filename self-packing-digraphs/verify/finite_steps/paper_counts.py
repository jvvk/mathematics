"""The two failure counts the paper states for weakened versions of the finite checks, enforced exactly.

Section 4 (Lemma 8): dropping the hypothesis a != c, b != d gives 112 failing configurations.
Section 5.2: restricting the preimages to three of the four vertices gives 38 failing configurations.
Each variant is built in memory from indep_finite.py by one textual change; exit 1 unless both counts match.
"""
import sys
from pathlib import Path

SRC = (Path(__file__).resolve().parent / "indep_finite.py").read_text()

def variant(old: str, new: str) -> dict:
    assert SRC.count(old) == 1, old
    ns: dict = {"__name__": "variant"}
    exec(compile(SRC.replace(old, new), "indep_finite_variant", "exec"), ns)
    return ns

a = variant("        if a == c or b == d:\n            continue\n", "")["partA"]()
_, b = variant("for pre in permutations(range(4), len(N)))", "for pre in permutations(range(3), len(N)))")["partB"]()
print("Lemma 8 without a != c, b != d: failing", a)
print("four-vertex check, preimages among three vertices: failing", b)
if (a, b) != (112, 38):
    print("FAIL: expected 112 and 38", file=sys.stderr)
    sys.exit(1)
