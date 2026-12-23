#!/bin/sh
# check.sh: the authoritative test. Runs all four checkers; passes only if each exits 0, its last non-empty line is
# ALL CHECKS PASSED, and it printed no GP error diagnostic.
# Usage: sh check.sh [extra arguments for recheck.py, e.g. --quick]
cd "$(dirname "$0")" || exit 2
status=0
run() {
  out=$("$@" 2>&1); st=$?
  printf '%s\n' "$out"
  last=$(printf '%s\n' "$out" | tail -n 1)
  # a GP error diagnostic (a line starting "  ***" that is not a warning) fails the run even if gp exits 0
  diag=$(printf '%s\n' "$out" | grep '^ *\*\*\*' | grep -Ev '^ *\*\*\* +([a-z_]+: )?Warning:' | head -n 1)
  if [ "$st" -ne 0 ] || [ "$last" != "ALL CHECKS PASSED" ] || [ -n "$diag" ]; then
    echo "CHECK FAILED: $* (exit $st)"; status=1
  fi
}
run gp -f -q --default colors=no certificate.gp
run python3 -I recheck.py "$@"
run gp -f -q --default colors=no certificate120.gp
run python3 -I recheck120.py
[ "$status" -eq 0 ] && echo "ALL FOUR CHECKERS PASSED"
exit $status
