#!/bin/sh
# Runs every fast check; any failure exits nonzero. Run from verify/.
set -e
export PYTHONDONTWRITEBYTECODE=1 MUTATION_RUN=1
cd certificates
[ -x certify ] || clang++ -O3 -std=c++17 -ffp-contract=off -fno-fast-math -fno-modules certify.cpp -o certify
python3 -B quadrilateral.py
python3 -B asymptotic.py 3
python3 -B check.py
cd ../independent
python3 -I expansion.py
python3 -I p4_cube.py
python3 -I recheck.py
