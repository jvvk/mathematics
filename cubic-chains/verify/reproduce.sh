#!/bin/sh
# Run from the directory containing this script. Writes only in ./build.
set -eu
mkdir -p build
export TMPDIR="$PWD/build"
export CLANG_MODULE_CACHE_PATH="$PWD/build"
for name in search finite verify
do
    "${CXX:-c++}" -std=c++17 -O3 "$name.cpp" -o "build/$name"
done
{
    ./build/search
    ./build/finite 385 949
    ./build/search upper
} >build/proof.txt
./build/verify <build/proof.txt
cmp proof.txt build/proof.txt
echo 'Regenerated certificate is identical.'
