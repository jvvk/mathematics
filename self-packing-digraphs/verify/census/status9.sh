#!/usr/bin/env bash
# Status of the n = 9 census. Prints parts done, totals so far and any failures.
# With --check: exit 0 only if all 64 parts are valid single summary lines with fpf_fail 0 and notpack 0, and the
# digraph counts total 868807131 (the number of digraphs of order 9 with 14 arcs, OEIS A052283).
set -uo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
check=0; [ "${1:-}" = "--check" ] && check=1
done_parts=0; bad_parts=0; N=0; F=0; P=0
for i in $(seq 0 63); do
  f=n9/part$i.txt
  [ -e "$f" ] || continue
  done_parts=$((done_parts+1))
  if awk 'NR==1 && /^digraphs [0-9]+ fpf_fail [0-9]+ notpack [0-9]+$/ {ok=1; next} {bad=1} END {exit !(ok && !bad)}' "$f"; then
    read -r _ n _ fpf _ np < "$f"; N=$((N+n)); F=$((F+fpf)); P=$((P+np))
    [ "$fpf" = 0 ] && [ "$np" = 0 ] || { echo "part $i reports failures: $(cat "$f")"; bad_parts=$((bad_parts+1)); }
  else
    echo "part $i is malformed"; bad_parts=$((bad_parts+1))
  fi
done
running=$(ls n9/*.tmp 2>/dev/null | wc -l | tr -d ' ')
echo "parts done $done_parts/64 | running $running | digraphs $N | no FPF $F | not packable $P | bad parts $bad_parts"
if [ $check = 1 ]; then
  if [ $done_parts = 64 ] && [ $bad_parts = 0 ] && [ $N = 868807131 ] && [ $F = 0 ] && [ $P = 0 ]; then
    echo "CHECK PASSED"; exit 0
  fi
  echo "CHECK FAILED"; exit 1
fi
