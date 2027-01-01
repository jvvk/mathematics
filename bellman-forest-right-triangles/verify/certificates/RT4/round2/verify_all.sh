#!/bin/sh
set -eu
cd "$(dirname "$0")"
# round1 is the sibling folder ../round1 (imported as the package round1 from the parent folder, and directly by values.py)
export PYTHONPATH="..:../round1${PYTHONPATH:+:$PYTHONPATH}"
(
 cd ../round1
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
