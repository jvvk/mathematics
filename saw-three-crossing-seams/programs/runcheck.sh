#!/bin/sh
# A new directory forces full recomputation. Supply a previous directory to resume.
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD"
case "$1" in
    2632550) g=44; dist=9; first=8; trial=trial.txt; cert=certificate.txt ;;
    2632780) g=48; dist=10; first=7; trial=trial48.txt; cert=certificate48.txt ;;
    *) exit 1 ;;
esac
run=${2:-$(mktemp -d "$PWD/replay.XXXXXXXX")}
echo "Replay directory $run"
mkdir -p "$run"
"${CXX:-c++}" -std=c++17 -pthread -O3 triple.cpp -o "$run/triple"
"${CXX:-c++}" -std=c++17 -O3 kernel.cpp -o "$run/kernel"
base=$PWD
certdir=$(cd "$base/../certificate" && pwd)
cd "$run"
python3 -B "$base/collect.py" tables "$1" "$g" 17 4
python3 -B "$base/verify.py" tables "$certdir/$trial" computations 17 "$dist" "$first" > result.txt
cmp result.txt "$certdir/$cert"
cat result.txt
python3 -B "$base/reference.py" tables
python3 -B "$base/small.py" tables
