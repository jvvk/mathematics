#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -z "${MATHLIB_CACHE_PATH:-}" ]; then
    lake exe cache get
    MATHLIB_CACHE_PATH=$(lake env printenv LEAN_PATH)
fi
export LEAN_PATH="$PWD:$MATHLIB_CACHE_PATH"
lean --version
for name in Finite Small Binom OuterCuts Runs Scan Maximum Potential Balance Incidence LocalBounds Positivity Diagonal TwoSides Influence Parameters Central Weights Blocks Degrees Plan Transport Shape Join Push Sperner Width; do
    echo "Checking $name"
    lean -o "$name.olean" "$name.lean"
done
