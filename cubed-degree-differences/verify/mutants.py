"""Plants wrong versions of the claims in check.py and confirms that each one is rejected. Usage: python3 mutants.py"""
import pathlib
import subprocess
import sys
import tempfile

SRC = (pathlib.Path(__file__).parent / "check.py").read_text()
MUTANTS = [
    ("wrong k in the words", "g(n, (n + 1) // 5), 0", "g(n, n // 5), 0"),
    ("weight A too small", "A, B = n * a + 3 * Y - X, n * b + 3 * X - Y\n            assert", "A, B = n * a + 2 * Y - X, n * b + 3 * X - Y\n            assert"),
    ("coupling too strong", "Y * Y + b * (a * X - X2)", "Y * Y + (b - 1) * (a * X - X2)"),
    ("correction doubled", ">= max(0, Y * (a - Y))", ">= max(0, Y * (2 * a - Y))"),
    ("no correction in the table", "- (a * A - b * B) * max(0, Y * (a - Y))", ""),
    ("wrong k in the table", "n, k = N + 1, (N + 2) // 5", "n, k = N + 1, (N + 1) // 5"),
    ("near range includes b = k", "(2 if r == 3 else 1)", "(2 if r == 3 else 0)"),
    ("constant 162/2000", "163 * X ** 5", "162 * X ** 5"),
    ("one box fewer", "[(0, 13, 24), (13, 24, 24)]", "[(0, 24, 24)]"),
    ("constant 164/2000 for g(k)", "2608 * N", "2624 * N"),
]


def run(text):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "check.py"
        f.write_text(text)
        return subprocess.run([sys.executable, str(f)], capture_output=True, text=True)


assert run(SRC).returncode == 0
for name, old, new in MUTANTS:
    assert SRC.count(old) == 1, name
    r = run(SRC.replace(old, new))
    assert r.returncode != 0 and "AssertionError" in r.stderr, f"NOT REJECTED: {name}"
print(f"{len(MUTANTS)} wrong versions, all rejected")
