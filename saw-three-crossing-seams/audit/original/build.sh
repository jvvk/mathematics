#!/bin/sh
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD/../replay/tmp"
export CLANG_MODULE_CACHE_PATH="$TMPDIR/modules"
c++ -O3 -std=c++17 -pthread ../given/triple.cpp -o triple
python3 -B ../given/collect.py tables 2632780 48 14 4
for table in tables/t*-*; do cmp "$table" "../replay/$table"; done
echo '28 files identical'
