#!/bin/sh
# check.sh: the authoritative test. Runs both checkers; passes only if each exits 0, its last non-empty line is
# ALL CHECKS PASSED, and it printed no GP error diagnostic.
cd "$(dirname "$0")" || exit 2
status=0
run() {
  out=$("$@" 2>&1); st=$?
  printf '%s\n' "$out"
  last=$(printf '%s\n' "$out" | tail -n 1)
  # a GP error diagnostic (a line starting "  ***" that is not a warning) fails the run even if gp exits 0
  diag=$(printf '%s\n' "$out" | grep '^ *\*\*\*' | grep -Ev '^ *\*\*\* +([a-z_]+: )?Warning:' | head -n 1)
  # any FAIL line fails the run, even if a success sentinel follows and the exit status is 0
  failline=$(printf '%s\n' "$out" | grep -m 1 'FAIL')
  if [ "$st" -ne 0 ] || [ "$last" != "ALL CHECKS PASSED" ] || [ -n "$diag" ] || [ -n "$failline" ]; then
    echo "CHECK FAILED: $* (exit $st)"; status=1
  fi
}
run gp -f -q --default colors=no certificate.gp
run python3 -I recheck.py
[ "$status" -eq 0 ] && echo "BOTH CHECKERS PASSED"
exit $status
