#!/bin/sh
# Cheap checks of both theorems from the independent recheck, about 5 minutes on one core.
#   ./run_all.sh | diff - expected.txt
# Needs a C++17 compiler and Python 3.11+ with numpy, scipy and ortools.
set -eu
cd "$(dirname "$0")/recheck"
c++ -O2 -std=c++17 -o enum enum.cpp
c++ -O2 -std=c++17 -o thm2 thm2.cpp
c++ -O3 -std=c++17 -o dlx dlx.cpp
echo "== Theorem 1: stars, anchors, orbit count of the 35,739 cases (enum.cpp)"
./enum | grep -v '^    reps [0-9]*/35739'
echo "== Theorem 1: certificates (lp_check.py check)"
python3 lp_check.py check
echo "== Proposition 9 (fractional_check.py)"
python3 fractional_check.py
echo "== Theorem 2: case lists and centralisers regenerated (thm2.cpp), compared with the shipped files"
T=$(mktemp -d)
cp thm2_cases.txt thm2_cent.txt "$T/"
./thm2
cmp thm2_cases.txt "$T/thm2_cases.txt" && cmp thm2_cent.txt "$T/thm2_cent.txt" && echo "thm2_cases.txt and thm2_cent.txt identical"
rm -rf "${T:?}"
echo "== Theorem 2: every case closed (thm2_verdict.py) and the audit of the split (thm2_audit.py)"
python3 thm2_verdict.py
python3 thm2_audit.py | grep -v '"seconds"'
