#!/bin/sh
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD/tmp" CLANG_MODULE_CACHE_PATH="$PWD/tmp/modules" PYTHONDONTWRITEBYTECODE=1
if [ ! -x triple ]; then c++ -O3 -std=c++17 -pthread triple.cpp -o triple; fi
if [ ! -x kernel ]; then c++ -O3 -std=c++17 kernel.cpp -o kernel; fi
python3 -B collect.py tables 2632780 48 17 4
python3 -B -u verify.py tables trial48.txt computations 17 10 7 > actual.txt
cmp actual.txt ../given/certificate48.txt && echo 'byte comparison PASS' || exit 1
python3 -B small.py tables
python3 -B reference.py tables
