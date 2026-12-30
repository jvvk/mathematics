#!/bin/sh
set -eu
export TMPDIR="$PWD"
"${CXX:-clang++}" -std=c++17 -O3 -fno-fast-math -ffp-contract=off cert.cpp -o cert
./cert
