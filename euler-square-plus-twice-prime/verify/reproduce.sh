#!/usr/bin/env bash
# Run the programs of verify/r3, verify/r3c and verify/r5ap listed in Appendix A of the paper;
# stops at the first failure. The programs in verify/extra and the Lean file are not run.
# Each compilation is on its own line, since set -e does not apply to the left side of &&.
set -eo pipefail
cd "$(dirname "$0")/r3"
for f in small checks characters triangle; do python3 -B $f.py; done
cd ../r3c
for f in small explicit experiment additive check_more; do python3 -B $f.py; done
cd ../r5ap
clang -O3 -ftrapv check.c -o check
./check | cmp - direct.out
clang -O3 -ftrapv three.c -o three
./three | cmp - three.out
python3 -B prior.py | cmp - prior.out
python3 -B prep.py | cmp - prep.out          # also writes initial.txt
clang++ -O3 -std=c++17 -ftrapv -fsanitize=undefined \
  -fno-sanitize-recover=all large.cpp -o large
./large | cmp - large.out
echo "all checks passed"
