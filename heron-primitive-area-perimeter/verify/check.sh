#!/bin/sh
# Runs every checker in this folder; fails unless each exits 0, prints its exact success line and no error.
set -e
cd "$(dirname "$0")"
check() {  # check <success line> <command...>
  want=$1; shift
  out=$("$@" 2>&1) || { echo "$out"; echo "FAILED (exit status): $*"; exit 1; }
  echo "$out"
  if echo "$out" | grep -Eq '(error|FAILED|\*\*\*)'; then echo "FAILED (diagnostic): $*"; exit 1; fi
  echo "$out" | grep -Fxq "$want" || { echo "FAILED (no '$want'): $*"; exit 1; }
}
check "ALL PAPER CLAIMS VERIFIED" python3 -I certificate.py
check "RECHECK PASSED" python3 -I recheck.py
for f in order.gp audit.gp remark1_rank.gp ec_ray98.gp; do
  check "$f: OK" sh -c "gp -q $f < /dev/null"
done
echo "ALL CHECKERS PASSED"
