#!/bin/bash
# Cheap checks (about a minute): q = 2 by two checkers, the bounds by two scripts, the finite audits for q <= 13.
# Pass "all" to add q = 16, 17, 19 (about eight more minutes, single core).
set -euo pipefail
cd "$(dirname "$0")"
(cd q2 && python3 -I -B claude_verify.py cycle-k3-q2.txt && python3 -I -B check.py cycle-k3-q2.txt)
(cd bounds && python3 -I -B bounds.py | diff - bounds.log && echo "bounds.py: output matches bounds.log" && python3 -I -B bounds_recheck.py)
cd finite
c++ -O3 -std=c++17 finite.cpp -o finite
c++ -O3 -std=c++17 audit.cpp -o audit
QS="3 4 5 7 8 9 11 13"; [ "${1:-}" = all ] && QS="$QS 16 17 19"
for q in $QS; do ./finite "$q" --emit 2>/dev/null | ./audit "$q"; done
