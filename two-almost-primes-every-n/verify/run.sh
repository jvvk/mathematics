#!/bin/sh
# sh run.sh uniform : the proof of Theorems 1-3 (minutes)
# sh run.sh         : also the long finite search of Proposition 1 (hours)
# Every proof program asserts its own conclusions; a failed assertion or a differing output stops the run.
set -eu
unset PYTHONOPTIMIZE 2>/dev/null || true
export TMPDIR="$PWD"
export CLANG_MODULE_CACHE_PATH="$PWD/modules"
python3 -B prep.py > prep.out
clang -std=c11 -O3 -ftrapv -Wall -Wextra direct.c -o direct
./direct > direct.out
python3 -B prior.py > prior.out
clang++ -std=c++17 -O3 -ftrapv -Wall -Wextra large.cpp -o large
./large > large.out
python3 -B audit.py > audit.out
python3 -B barrier.py > barrier.out
outs="prep prior direct large audit barrier"
if [ "${1:-}" != uniform ]; then
    clang -std=c11 -O3 -ftrapv -Wall -Wextra finite.c -o finite
    ./finite > finite.out
    python3 -B record.py > record.out
    outs="$outs finite record"
fi
for f in $outs; do
    cmp -s "$f.out" "expected/$f.out" || { echo "OUTPUT DIFFERS: $f.out"; exit 1; }
done
echo "all outputs match expected/"
# Exploratory, not part of any proof: python3 -B start.py (histogram of least Omega(ab), N <= 2048);
# search_barrier.py (writes patterns.txt for barrier.py; needs numpy and scipy).
