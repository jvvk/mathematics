#!/bin/sh
# Build one certificate program and run both patches, then assert the contradiction.
# Usage: run_cert.sh <source.cpp> <depth|Y> <earlier_stage> <target_stage> <args after the sign...>
# The environment variable CUTOFF (required) is the depth (or Y) cutoff of the counting argument.
# Example: CUTOFF=1e-44 sh run_cert.sh cert.cpp depth 209 210 350 35   (runs ./cert 210 1 350 35 and ./cert 210 -1 350 35)
# Optional OUT=<prefix> keeps the outputs as <prefix>-high.txt and <prefix>-low.txt.
# Exit 0: contradiction certified. Exit 1: a program assertion or a check failed. Other: build error or crash.
: "${CUTOFF:?set CUTOFF to the depth or Y cutoff}"
src=$1; kind=$2; j=$3; shift 3
target=$1; shift
dir=$(mktemp -d); bin=$dir/prog
clang++ -O3 -std=c++17 "$src" -o "$bin" -I/opt/homebrew/include -L/opt/homebrew/lib -lmpfr -lgmp || exit 2
for sign in 1 -1; do
  "$bin" "$target" "$sign" "$@" > "$bin.$sign" 2> "$bin.$sign.err"; st=$?
  if [ $st -ne 0 ]; then
    cat "$bin.$sign.err" >&2
    if [ $st -eq 134 ] && grep -q "Assertion failed" "$bin.$sign.err"; then
      echo "REJECTED: program assertion failed (sign $sign)" >&2; exit 1
    fi
    exit $st
  fi
done
if [ -n "$OUT" ]; then cp "$bin.1" "$OUT-high.txt"; cp "$bin.-1" "$OUT-low.txt"; fi
case $(basename "$src") in   # log10 of the fresh error allowance B of each program (Table 2)
  cert.cpp) logb=-190 ;; fast.cpp) logb=-340 ;; cert3.cpp) logb=-571.95 ;; *) logb= ;;
esac
python3 -I "$(dirname "$0")/check_cert.py" "$kind" "$bin.1" "$bin.-1" "$j" "$CUTOFF" $logb
