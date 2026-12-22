#!/bin/sh
# check.sh: run both checkers; pass only if each exits 0 AND its last non-empty line is ALL CHECKS PASSED.
# Usage: sh check.sh [extra arguments for recheck.py, e.g. --quick]
cd "$(dirname "$0")" || exit 2
status=0
run() {
  out=$("$@" 2>&1); st=$?
  printf '%s\n' "$out"
  last=$(printf '%s\n' "$out" | tail -n 1)
  if [ "$st" -ne 0 ] || [ "$last" != "ALL CHECKS PASSED" ]; then
    echo "CHECK FAILED: $* (exit $st)"; status=1
  fi
}
run gp -q certificate.gp
run python3 -I recheck.py "$@"
[ "$status" -eq 0 ] && echo "BOTH CHECKERS PASSED"
exit $status
