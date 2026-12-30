#!/bin/sh
# Run in verify/certificates. Requires Python 3 with python-flint, sympy and numpy.
# Writes fresh outputs to out/ and compares them with the archived files; the archive is never overwritten.
# Assumes IEEE binary64 arithmetic with round-to-nearest (no fused multiply-add, no fast-math).
set -eu
mkdir -p out
clang++ -O3 -std=c++17 -ffp-contract=off -fno-fast-math -fno-modules certify.cpp -o certify
python3 -B explore.py > out/explore.txt
python3 -B asymptotic.py 5 > out/coefficients.txt
for n in 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25
do
    if [ "$n" -eq 5 ]; then d=34
    elif [ "$n" -lt 12 ]; then d=30
    else d=29
    fi
    ./certify "$n" "$d"
done > out/table.txt
python3 -B check.py > out/checks.txt
for f in explore.txt coefficients.txt table.txt checks.txt; do cmp "out/$f" "$f"; done
echo 'regenerated outputs identical to the archive'
