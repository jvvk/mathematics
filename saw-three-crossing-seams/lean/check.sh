#!/bin/zsh
set -e
export LEAN_NUM_THREADS=4
mkdir -p .lake/build/lib/lean/SawBound
# Resolve the existing dependencies once. Never ask Lake to build them.
lean_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$lean_path"
zmodload zsh/datetime

base=(Defs Factorization Cut LowerBound Strict Positive Strips Partition Join Caps Single
      Seam Columns Triple Trace Runs Four Dissect Invariants Vertical Wires Splice
      Reverse Reflection ColumnPath HalfColumn OneColumn Certificate Chains Recovery Basic)
round2=(Packed ReadTable Tables RawImages CleanImages Convolution Transpose Tests Digits
        Computed Intervals Transfer Mirror Schedule BoxBounds StripFacts PairBounds
        TransportBounds Verified Main)
case "$1" in
  all) lean_modules=($base $round2) ;;
  round2) lean_modules=($round2) ;;
  *) lean_modules=("$1") ;;
esac
for module in $lean_modules; do
  start=$EPOCHREALTIME
  nice -n 15 lean -o .lake/build/lib/lean/SawBound/$module.olean SawBound/$module.lean
  elapsed=$(printf "%.2f" $(( EPOCHREALTIME - start )))
  count=$(grep -c sorry SawBound/$module.lean || true)
  echo "- SawBound/$module.lean — ${2:-$1} ($elapsed s, sorry count $count)." | tee -a PROGRESS.md
  [[ $count == 0 ]] || exit 1
done
