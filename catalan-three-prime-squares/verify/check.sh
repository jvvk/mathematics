#!/bin/sh
# Runs every check of the paper. Each script asserts the numbers the paper states and prints OK.
# A failing script (assertion, crash or missing dependency) stops the run with its output.
set -e
cd "$(dirname "$0")"
for s in search_a.py "search_b.py 60000" distinct_small.py local_densities.py fourier_counts.py \
         certify_L_B0.py certify_B14_23.py float_L_B0.py float_B14_23.py; do
  echo "== $s"
  if ! out=$(python3 -I -B $s 2>&1); then
    printf '%s\n' "$out"
    echo "FAILED: $s"
    exit 1
  fi
  printf '%s\n' "$out" | tail -1
done
echo "ALL CHECKS PASSED"
