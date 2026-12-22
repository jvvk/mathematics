#!/usr/bin/env bash
# n = 9 census, 2n-4 = 14 arcs, in 64 resumable parts. Usage: bash census9.sh [parallel jobs]
# Needs nauty (geng, directg) on PATH and ./fpf built from fpf.c. Each part is written only if every stage of
# its pipeline succeeds and its output is a valid summary with notpack 0 and fpf_fail 0; an existing part is
# reused only if it passes the same validation. Ends with status9.sh --check, whose exit status it returns.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
valid() { # exactly one line "digraphs N fpf_fail 0 notpack 0" with N >= 0 (some of the 64 parts are empty)
  [ -s "$1" ] && awk 'NR==1 && /^digraphs [0-9]+ fpf_fail 0 notpack 0$/ {ok=1; next} {bad=1} END {exit !(ok && !bad)}' "$1"
}
if [ "${1:-}" = "--part" ]; then
  i=$2
  valid "n9/part$i.txt" && exit 0
  rm -f "n9/part$i.txt" "n9/part$i.tmp"
  timeout 7200 bash -c "set -o pipefail; geng -q 9 $i/64 | directg -q -e14 | ./fpf 0" > "n9/part$i.tmp"
  valid "n9/part$i.tmp" || { echo "part $i produced invalid output" >&2; exit 1; }
  mv "n9/part$i.tmp" "n9/part$i.txt"
  exit 0
fi
mkdir -p n9
seq 0 63 | xargs -P "${1:-3}" -n 1 bash ./census9.sh --part
exec bash ./status9.sh --check
