#!/bin/sh
set -eu
export PYTHONPATH=../../deg3-17
python3 -B independent.py > independent.txt
python3 -B tests.py > tests.txt
