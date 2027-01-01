#!/bin/sh
set -eu
cd "$(dirname "$0")"
for script in constants localize charges pressure_check counts switch6 example samples
do
    echo "Checking $script.py"
    python3 -B -E "$script.py"
done
