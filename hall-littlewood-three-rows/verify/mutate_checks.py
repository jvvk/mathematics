"""Mutation harness: plant a wrong formula in each check script and confirm the check then reports a validation failure.

    python3 -I mutate_checks.py        (run from verify/; writes mutation_results.md; exit 0 iff every mutant is rejected)

Each mutant is a copy of a check script written next to the original (so its relative imports and data paths still
work), run once, and deleted. A mutant counts as REJECTED only if it exits with code 1 and prints its VALIDATION FAILED marker within the time
limit; a timeout, a zero exit, a crash or any other exit is a FAILURE of the harness. The unmodified scripts are run first as positive controls (must exit 0).
"""

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIMIT = 900

MUTANTS = [
    (
        "codex_r3/three_rows.py",
        "Kostant weight w_r = q^r instead of q^(r-1)",
        "return Z if a<0 else O if a==0 else Q**(a-1)",
        "return Z if a<0 else O if a==0 else Q**a",
    ),
    (
        "codex_r3/three_rows.py",
        "grouped weight drops the middle root factor",
        "w(a-v)*w(v)*w(d-v)",
        "w(a-v)*w(d-v)",
    ),
    (
        "codex_r3/three_rows.py",
        "straightening coefficient t^(l+1)-t^l instead of t^(l+1)-t^(l-1)",
        "out+=sum(((T**(l+1)-T**(l-1))*seq(h-l)",
        "out+=sum(((T**(l+1)-T**l)*seq(h-l)",
    ),
    (
        "fable_r3/rowrem.py",
        "row-removal weight (1+t)^c instead of (1+t)^(c-1)",
        "if x>0: p=pmul(p,ppow(T1,x-1))",
        "if x>0: p=pmul(p,ppow(T1,x))",
    ),
    (
        "fable_r3/rowrem.py",
        "first-row recursion sums |i| = lambda_1 - mu_1 + 1",
        "for j in compositions_bounded(lam[0]-mu[0],l-1):",
        "for j in compositions_bounded(lam[0]-mu[0]+1,l-1):",
    ),
    (
        "lead_r4/recheck_recursion.py",
        "correction weight g_j = t(1+2t)^(j-2) instead of t(1+t)^(j-2)",
        "r = pmul(r, (1, 1))",
        "r = pmul(r, (1, 2))",
    ),
    (
        "lead_r4/recheck_recursion.py",
        "operator C: exponent C(d+1,2) instead of C(d,2)",
        "e += d * (d - 1) // 2",
        "e += d * (d + 1) // 2",
    ),
    (
        "codex_r4/positive_recursion.py",
        "correction weight g_j = (1+t)^(j-2) (drops the factor t)",
        "weight*T*Q**(i-2)",
        "weight*Q**(i-2)",
    ),
    (
        "codex_r4/positive_recursion.py",
        "operator C: exponent C(d,2) instead of C(d+1,2)",
        "out*=T**(d*(d+1)//2)",
        "out*=T**(d*(d-1)//2)",
    ),
]
ARGS = {"codex_r3/three_rows.py": [], "fable_r3/rowrem.py": ["6"], "lead_r4/recheck_recursion.py": ["compute/data", "8"], "codex_r4/positive_recursion.py": ["8"]}


def run(path: Path, args: list[str]) -> str:
    try:
        r = subprocess.run(
            [sys.executable, "-I", str(path), *args],
            cwd=HERE,
            capture_output=True,
            timeout=LIMIT,
        )
    except subprocess.TimeoutExpired:
        return "TIMEOUT"
    if r.returncode == 0:
        return "EXIT0"
    # a rejection must be the script's own validation failure: exit 1 with its marker; anything else (signal,
    # unrelated exception, other exit code) is a crash and counts as a harness failure
    if r.returncode == 1 and b"VALIDATION FAILED" in r.stdout:
        return "VALIDATION FAILED"
    return f"CRASH(rc={r.returncode})"


def main() -> int:
    rows, ok = [], True
    for script in ARGS:
        res = run(HERE / script, ARGS[script])
        good = res == "EXIT0"
        ok &= good
        rows.append(
            f"| control | {script} unmodified | {res} | {'ACCEPTED (ok)' if good else 'FAIL'} |"
        )
    for i, (script, what, old, new) in enumerate(MUTANTS):
        src = (HERE / script).read_text()
        if src.count(old) < 1:
            rows.append(f"| {i} | {what} | pattern missing | FAIL |")
            ok = False
            continue
        mut = HERE / script.replace(".py", f"_mut{i}.py")
        mut.write_text(src.replace(old, new))
        try:
            res = run(mut, ARGS[script])
        finally:
            mut.unlink()
        good = res == "VALIDATION FAILED"
        ok &= good
        rows.append(
            f"| {i} | {script}: {what.replace('|', chr(92) + '|')} | {res} | {'REJECTED (ok)' if good else 'FAIL'} |"
        )
    text = (
        "# Mutation results\n\n| # | mutant | exit | verdict |\n|---|---|---|---|\n"
        + "\n".join(rows)
    )
    text += f"\n\nOverall: {'PASS' if ok else 'FAIL'}\n"
    (HERE / "mutation_results.md").write_text(text)
    print(text)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
