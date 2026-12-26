#!/bin/sh
# Independent recheck of the degree 18-21 bounds (python-flint ball arithmetic; no shared computation with
# ../../deg18-21 except that finish.py compares against its moments.txt and certificate.txt, and checkweights.py
# and edges.py import its weights/caps to test them). Run from this folder.
set -eu
export PYTHONPATH=../../deg18-21
python3 -B upper.py > upper.txt
python3 -B quad.py
python3 -B backward.py
python3 -B finish.py > finish.txt
python3 -B checkweights.py > weightresult.txt
python3 -B edges.py > edges.txt
python3 -B geometry.py > geometry.txt
