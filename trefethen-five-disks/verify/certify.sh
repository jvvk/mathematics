#!/bin/sh
set -eu
python3 gl.py > gauss.txt
sh build lower
./lower > lower.log
sh build cert
export OMP_NUM_THREADS=8
./cert 0 3e-15 .19 > cert0.log
./cert 1 3e-15 .19 > cert1.log
./cert 2 1.5e-14 .2 > cert2.log
./cert 3 1.5e-14 .15 > cert3.log
python3 verify.py
