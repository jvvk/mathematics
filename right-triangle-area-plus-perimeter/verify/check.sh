#!/bin/sh
# Reproduce every computational claim of the paper. About 30 seconds in all.
set -e
cd "$(dirname "$0")"
cc -O2 -o census census.c -lm
./census 1e15 > census-1e15.out 2> census-1e15.err
python3 -I check_census.py census-1e15.err
python3 -I recheck.py
python3 -I family.py
echo "ALL CHECKS PASSED"
