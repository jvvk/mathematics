"""Reproduce every computation in the paper, in order. Needs Python 3 with python-flint 0.9.0, mpmath and sympy;
steps 9 and 13 need PARI/GP 2.19 (gp on PATH). Each program's recorded output is the .log file with the same
stem (local_survivors.gp -> local_survivors.log); steps 9 and 13 rewrite theirs. Stops at the first failure.

  python3 run_all.py            # all steps
  python3 run_all.py 3 6        # steps 3 to 6 only (the quick ones)

Step                              paper                                   time (Apple M-series)
 1 verify_prime_intervals.py      Thm 1.2, range I                        ~20 min
 2 verify_prime_powers.py         Thm 1.2, range II                       ~10 min on 3 threads
 3 check_prime_windows.py         Prop 5.3                                seconds
 4 verify_million.py              Thm 1.2, range III                      ~2 min
 5 verify_degrees_17.py           Thm 1.3, program 1 (d = 1..17)          ~1 min
 6 selftest.py                    Lemma 2.1                               seconds
 7 ddf_tables.py                  Thm 1.3, program 2 (table)              ~35 min; skips primes already in
                                                                          ddf_tables.jsonl (delete it to recompute)
 8 cover.py                       Thm 1.3, program 2 (sweep)              ~5 min
 9 gp local_factor_degrees.gp     Remark 3.2 (writes its .log)            ~10 min
10 check_local_rules.py           Thm 1.4, Remark 3.2, identity (4)       seconds
11 check_local_rules_mutants.py   negative controls for step 10           ~1 min
12 shifted_coefficients.py 8      Section 6                               seconds
13 gp local_survivors.gp          Section 6 (writes its .log)             ~40 min
14 recheck_ranges_1_2.py          Thm 1.2, ranges I-II, independent code  ~40 min
"""

import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PY = [sys.executable, "-B"]
STEPS = [
    PY + ["verify_prime_intervals.py"],
    PY + ["verify_prime_powers.py", "--threads", "3"],
    PY + ["check_prime_windows.py"],
    PY + ["verify_million.py"],
    PY + ["verify_degrees_17.py"],
    PY + ["selftest.py"],
    PY + ["ddf_tables.py", "40000", "60"],
    PY + ["cover.py", "1", "17"],
    ["gp", "-q", "local_factor_degrees.gp"],
    PY + ["check_local_rules.py"],
    PY + ["check_local_rules_mutants.py"],
    PY + ["shifted_coefficients.py", "8"],
    ["gp", "-q", "local_survivors.gp"],
    PY + ["recheck_ranges_1_2.py"],
]


def run_gp(cmd: list[str]) -> int:
    """gp exits 0 even after an error, so require the script's final 'check passed' line; keep stdout as the log."""
    r = subprocess.run(
        cmd, cwd=HERE, stdin=subprocess.DEVNULL, capture_output=True, text=True
    )
    log = os.path.join(HERE, cmd[-1].replace(".gp", ".log"))
    print(r.stdout[-400:], end="")
    errors = [ln for ln in (r.stdout + r.stderr).splitlines() if "***" in ln and "Warning" not in ln]
    if r.returncode or "check passed" not in r.stdout or errors:
        open(log + ".failed", "w").write(r.stdout)  # the committed log is left untouched
        print(r.stderr[-2000:], file=sys.stderr)
        return r.returncode or 1
    open(log, "w").write(r.stdout)
    return 0


def main() -> None:
    lo, hi = (
        (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (1, len(STEPS))
    )
    for i in range(lo, hi + 1):
        cmd = STEPS[i - 1]
        print(
            f"== step {i}: {' '.join(cmd[2:] if cmd[0] == sys.executable else cmd)}",
            flush=True,
        )
        rc = (
            run_gp(cmd)
            if cmd[0] == "gp"
            else subprocess.run(cmd, cwd=HERE, stdin=subprocess.DEVNULL).returncode
        )
        if rc:
            sys.exit(f"step {i} failed with exit code {rc}")
    print("all steps passed")


if __name__ == "__main__":
    main()
