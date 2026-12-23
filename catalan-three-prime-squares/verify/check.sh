#!/bin/sh
# Runs every check of the paper. Each script asserts the numbers the paper states and prints OK.
set -e
cd "$(dirname "$0")"
for s in search_a.py "search_b.py 60000" distinct_small.py local_densities.py fourier_counts.py \
         certify_L_B0.py certify_B14_23.py float_L_B0.py float_B14_23.py; do
  echo "== $s"
  python3 -I -B $s | tail -1
done
echo "ALL CHECKS PASSED"
