#!/bin/bash
# Runs every check and prints the output recorded in expected.txt. Needs python3 and a C++17 compiler.
set -e -o pipefail; cd "$(dirname "$0")"
${CXX:-c++} -O3 -std=c++17 -o solve2 solve2.cpp
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
solve() { python3 -I -c 'import sys; sys.path.insert(0, "."); from counter import *
a = sys.argv[1:]; V, A = build(*map(int, a[:5]), *a[5:]); print(len(V)); [print("".join(map(str, r))) for r in A]' "$@" | ./solve2; }
job() { local f=$1; shift; { echo "k N J W seed = $*: $(solve "$@")"; } > "$T/$f"; }
python3 check_solver.py 2>/dev/null > "$T/00" & p="$!"
job 01 2 2 0 400 1 & p="$p $!"; job 02 2 2 1 500 1 & p="$p $!"; job 03 2 5 0 500 1 & p="$p $!"
job 04 2 2 2 600 4 & p="$p $!"; job 07 2 2 0 400 1 jump & p="$p $!"; job 08 2 2 0 400 1 notrap & p="$p $!"; job 09 2 5 0 400 1 notwin & p="$p $!"
for q in $p; do wait "$q"; done
job 05 2 5 1 700 2 & p="$!"; job 06 2 8 0 700 3 & p="$p $!"; python3 check_proof.py > "$T/10" & p="$p $!"
for q in $p; do wait "$q"; done
for m in jump notrap nouniform freestart tight; do
  { if python3 check_proof.py $m > "$T/x$m"; then echo "mutant $m NOT rejected"; else grep -q '^FAIL' "$T/x$m" && grep -q 'FAILED$' "$T/x$m" && echo "mutant $m rejected by check_proof"; fi; } > "$T/11$m" & done; wait
cat "$T"/[01]*
