#!/bin/sh
set -eu
mkdir -p build
export TMPDIR="$PWD/build"
clang++ -std=c++17 -O3 -ftrapv -fmodules-cache-path="$PWD/build" contract.cpp -o build/contract
# Outputs are written under build/ and moved here only when every step succeeds,
# so a failing run (or a planted error) leaves the released files untouched.
python3 -B fourier.py > build/moments.txt
python3 -B caps.py > build/caps.txt
(cd build && python3 -B ../combine.py > certificate.txt)
mv build/moments.txt build/caps.txt build/certificate.txt .
cat certificate.txt
