#!/bin/sh
# Cheap checks of both theorems from the independent recheck, about 5 minutes on one core.
#   ./run_all.sh > out.txt && diff out.txt expected.txt
# Needs a C++17 compiler and Python 3.11+ with numpy, scipy and ortools (PYTHON selects the interpreter).
# Every producer writes to a file first, so a failing program stops the script (set -e) before any filtering.
set -eu
PY=${PYTHON:-python3}
cd "$(dirname "$0")/recheck"
T=$(mktemp -d)
trap 'rm -rf "${T:?}"' EXIT
c++ -O2 -std=c++17 -o enum enum.cpp
c++ -O2 -std=c++17 -o thm2 thm2.cpp
c++ -O3 -std=c++17 -o dlx dlx.cpp
echo "== Theorem 1: stars, anchors, orbit count of the 35,739 cases (enum.cpp; writes planes.txt, reps_planes.txt)"
./enum > "$T/enum.txt"
grep -v '^    reps [0-9]*/35739' "$T/enum.txt"
echo "== Theorem 1: certificates (lp_check.py check)"
"$PY" lp_check.py check
echo "== Proposition 9 (fractional_check.py)"
"$PY" fractional_check.py
echo "== Theorem 2: case lists and centralisers regenerated (thm2.cpp), compared with the shipped files"
cp thm2_cases.txt thm2_cent.txt "$T/"
if ./thm2 > "$T/thm2.txt"; then cat "$T/thm2.txt"; else cat "$T/thm2.txt"; cp "$T/thm2_cases.txt" "$T/thm2_cent.txt" .; exit 1; fi
ok=1
cmp -s thm2_cases.txt "$T/thm2_cases.txt" || ok=0
cmp -s thm2_cent.txt "$T/thm2_cent.txt" || ok=0
cp "$T/thm2_cases.txt" "$T/thm2_cent.txt" .   # always restore the shipped reference files
if [ "$ok" -ne 1 ]; then echo "CHECK FAILED: regenerated case files differ"; exit 1; fi
echo "thm2_cases.txt and thm2_cent.txt identical"
echo "== Theorem 2: every case closed (thm2_verdict.py), the audit of the split (thm2_audit.py), verdict fixtures"
"$PY" thm2_verdict.py
"$PY" thm2_audit.py > "$T/audit.txt"
grep -v '"seconds"' "$T/audit.txt"
PYTHON="$PY" sh verdict_fixtures.sh
