#!/bin/sh
set -eu
python3 sample.py > sample.log
sh build mc
sh build direct
export OMP_NUM_THREADS=2
./mc 100 > mc.log
./direct 16 24 32 > direct.log
python3 polar.py > polar.log
sh build mathcheck
./mathcheck > mathcheck.log
