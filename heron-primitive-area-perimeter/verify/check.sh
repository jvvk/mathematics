#!/bin/sh
# Runs every checker in this folder; fails unless each prints its success line.
set -e
cd "$(dirname "$0")"
run() { out=$("$@" 2>&1) || { echo "$out"; echo "FAILED: $*"; exit 1; }; echo "$out"; }
need() { echo "$1" | grep -q "$2" || { echo "FAILED: missing '$2'"; exit 1; }; }
o=$(run python3 -I certificate.py); echo "$o"; need "$o" "ALL PAPER CLAIMS VERIFIED"
o=$(run python3 -I recheck.py); echo "$o"; need "$o" "RECHECK PASSED"
for f in order.gp audit.gp remark1_rank.gp; do
  o=$(run gp -q "$f" < /dev/null); echo "$o"
  echo "$o" | grep -qi "error\|\*\*\*" && { echo "FAILED: $f reported an error"; exit 1; }
  need "$o" "$f: .*OK"
done
echo "ALL CHECKERS PASSED"
