"""Mutation test for leaf.py (Lemmas 5.1, 5.2). Each mutant plants one wrong step in the lift; it must be rejected by
the specific assertion 'lifted cover invalid' (a timeout, crash or other error counts as a harness failure).
The unmutated checker must pass. Exits nonzero if any expectation fails."""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = open(os.path.join(HERE, "leaf.py")).read()
MUTANTS = {
    "omit wrong endpoint": ("cand = [v for v in (u, w) if not (nbr[v] & unm)]", "cand = sorted((u, w), key=lambda v: -len(nbr[v] & unm))"),
    "D unpaid": ("X_full = X | D", "X_full = set(X)"),
}
def run(src: str, mode: str, seed: str) -> tuple[int, str]:
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "leaf_m.py"); open(f, "w").write(src)
        try:
            p = subprocess.run([sys.executable, "-I", f, mode, seed, "300"], capture_output=True, text=True, timeout=300)
        except subprocess.TimeoutExpired:
            return -999, "TIMEOUT"
        return p.returncode, p.stdout + p.stderr
ok = True
for mode, seed in (("leaf", "1"), ("equal", "2")):
    rc, out = run(SRC, mode, seed)
    good = rc == 0 and "all assertions passed" in out
    print(f"original {mode}: {'PASS' if good else 'FAIL'}"); ok &= good
    for name, (a, b) in MUTANTS.items():
        assert SRC.count(a) == 1, name
        rc, out = run(SRC.replace(a, b), mode, seed)
        rejected = rc not in (0, -999) and "AssertionError: lifted cover invalid" in out
        print(f"mutant '{name}' {mode}: {'REJECTED' if rejected else 'NOT REJECTED (' + str(rc) + ')'}"); ok &= rejected
if not ok:
    sys.exit(1)
print("all mutants rejected, original passes")
