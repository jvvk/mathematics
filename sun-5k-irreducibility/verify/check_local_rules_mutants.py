"""Mutation test for check_local_rules.py: plant wrong versions of the rules it checks and confirm that each one
is rejected by a failed assertion. A crash (any other exception) or a timeout is recorded separately and does
NOT count as a rejection. Exits 1 unless every mutant is rejected by an assertion and the unmutated program passes.

    python3 check_local_rules_mutants.py      (recorded output: check_local_rules_mutants.log)
"""

import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = open(os.path.join(HERE, "check_local_rules.py")).read()

# (name, text in check_local_rules.py, wrong replacement). Each replacement states a stricter, false rule.
MUTANTS = [
    ("base-5 digit 2 allows only 0", "2:{0,2}", "2:{0}"),
    ("base-5 digit 1 allows only 0", "1:{0,1}", "1:{0}"),
    (
        "binary rule without the low part e",
        "for e in range(N % (1 << r0) + 1)",
        "for e in range(1)",
    ),
    (
        "2-adic valuation without carries",
        "assert v2 == 3*s(k,2) + c",
        "assert v2 == 3*s(k,2)",
    ),
    ("identity (4) with factor 4 for 5", "coef[j+1] -= 5*a(j)", "coef[j+1] -= 4*a(j)"),
    ("5-adic unit part sign (+1)^k", "== (-1)**k % 5", "== 1"),
]


def run(src: str) -> tuple[str, str]:
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "check_local_rules.py")
        open(path, "w").write(src)
        try:
            r = subprocess.run(
                [sys.executable, "-B", path],
                cwd=HERE,
                capture_output=True,
                text=True,
                timeout=300,
            )
        except subprocess.TimeoutExpired:
            return "TIMEOUT", ""
    if r.returncode == 0:
        return "PASSED", r.stdout.strip()
    last = (r.stderr.strip().splitlines() or [""])[-1]
    return ("ASSERTION" if last.startswith("AssertionError") else "CRASH"), last


def main() -> None:
    ok = True
    status, out = run(SRC)
    print(f"unmutated: {status} {out}")
    ok &= status == "PASSED"
    for name, old, new in MUTANTS:
        assert SRC.count(old) == 1, ("mutation site not unique", name)
        status, detail = run(SRC.replace(old, new))
        rejected = status == "ASSERTION"
        ok &= rejected
        print(
            f"{'rejected' if rejected else 'NOT REJECTED'}: {name} ({status}: {detail})"
        )
    print("all mutants rejected by assertions" if ok else "mutation test FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
