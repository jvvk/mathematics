#!/bin/bash
# Pentagram certificate (about 2 minutes for L=22; L=26 takes longer) and checks. Run from verify/.
set -eu
clang++ -std=c++20 -O3 -fno-fast-math -ffp-contract=off certify.cpp -o check
./check 22 | tail -2 | diff - <(tail -2 result22.txt) && echo "certificate L=22 reproduces result22.txt"
./check 26 | tail -2 | diff - <(tail -2 result26.txt) && echo "certificate L=26 reproduces result26.txt"
python3 check_claim.py      # the outputs prove the bounds stated in the note
python3 crosscheck.py       # rational checks of the constants in PROOF.md
python3 reduction_check.py  # independent: slice length against Cartesian geometry, Monte Carlo
python3 quad_check.py       # independent: tanh-sinh quadrature in other coordinates
