#!/bin/sh
# Everything except the full 10 x 10 box search. Output must equal expected.txt.
set -e
python3 -I bound.py
python3 -I translation_baseline.py
python3 -I check_paper.py 150 5
python3 -I check_density.py
python3 -I check_lean_hypotheses.py
cc -O2 -o tile_dump tile_dump.c
./tile_dump 6 6 40 0 | python3 -I check_dump.py 6
