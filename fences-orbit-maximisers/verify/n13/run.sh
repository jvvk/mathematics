#!/usr/bin/env bash
# Section 6 of the paper: g(13) = 54954900. Needs nauty (gentreeg, headers, libnauty.a; NAUTY=<prefix>, default
# from Homebrew), a C++17 compiler, and Python with networkx and numpy for the second program.
# 1. grow.cpp: connected posets with e >= t on 12 and 13 points, compared with the shipped lists;
# 2. grow.cpp against the exhaustive counts on 8 and 9 points; 3. second.py, no shared code, same four cases;
# 4. assemble.py: the maximum over all sums of components. Parts 1 to 3 run side by side.
set -euo pipefail
cd "$(dirname "$0")"
NAUTY=${NAUTY:-$(brew --prefix nauty)}; PY=${PYTHON:-python3}
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
c++ -O3 -std=c++17 -I"$NAUTY/include" grow.cpp -o "$W/grow" "$NAUTY/lib/libnauty.a"
grow() { gentreeg -p -q "$1" | "$W/grow" "$1" "$2" 4 2>/dev/null >"$W/g$1"; }
pids=()
grow 12 4227300 & pids+=($!)
grow 13 54954900 & pids+=($!)
grow 8 700 & pids+=($!)
grow 9 5000 & pids+=($!)
for a in "8 700" "9 5000" "12 4227300" "13 54954900"; do
  set -- $a; "$PY" second.py "$1" "$2" >"$W/s$1" & pids+=($!)
done
for p in "${pids[@]}"; do wait "$p"; done
fail=0
check() { if [ "$2" = "$3" ]; then echo "ok   $1: $2"; else echo "FAILED $1: $2, expected $3"; fail=1; fi; }
for c in "8 866 1613" "9 2196 9348" "12 4867 2166480" "13 2604 2395350"; do
  set -- $c
  best=$(sed -n 's/.*f=\([0-9]*\).*/\1/p' "$W/g$1" | sort -n | tail -1)
  check "grow.cpp, $1 points" "$(sed -n 's/^TOTAL //p' "$W/g$1") $best" "$2 $3"
  check "second.py, $1 points" "$(sed -n 's/^TOTAL \([0-9]*\) best f \([0-9]*\)$/\1 \2/p' "$W/s$1")" "$2 $3"
done
for k in 12 13; do check "shipped top$k.txt" "$(sort "$W/g$k" | cksum)" "$(sort top$k.txt | cksum)"; done
"$PY" -I assemble.py || fail=1
if [ "$fail" = 0 ]; then echo "ALL PASS"; else echo "FAILED"; exit 1; fi
