#!/bin/sh
set -eu
cd "$(dirname "$0")"
(
 cd round1
 python3 -B verify.py
 python3 -B near30.py
 python3 -B table.py
 python3 -B examples.py
)
python3 -B asrun.py
python3 -B batch.py
python3 -B capverify.py
python3 -B slverify.py
python3 -B extra.py
python3 -B values.py
python3 -B crossover.py
python3 -B ends.py
echo 'PASS all interval certificates'
