#!/bin/sh
# Section 11 (Theorem 4 and Proposition 2). sh run.sh : certificates (seconds); sh run.sh full : also the finite search (hours).
set -eu
unset PYTHONOPTIMIZE 2>/dev/null || true
cd "$(dirname "$0")"
mkdir -p replay
for f in check margin record; do
    python3 -B "$f.py" > "replay/$f.out"
    cmp "$f.out" "replay/$f.out" || { echo "OUTPUT DIFFERS: $f.out"; exit 1; }
done
echo "Python checks match."
if [ "${1:-}" = full ]; then
    clang++ -O3 -std=c++17 -pthread extend.cpp -o replay/extend
    replay/extend > replay/finite.out
    cat extend.out more.out > replay/expected.out
    cmp replay/expected.out replay/finite.out
    echo "All finite blocks match."
fi
