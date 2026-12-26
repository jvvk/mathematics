#!/bin/sh
set -eu
mkdir -p build
export TMPDIR="$PWD/build"
clang++ -std=c++17 -O3 -ftrapv -fmodules-cache-path="$PWD/build" contract.cpp -o build/contract
python3 -B fourier.py > moments.txt
python3 -B caps.py > caps.txt
python3 -B combine.py > certificate.txt
cat certificate.txt
