#!/bin/sh
# Compile one Lean file of this project (used by the mutation suite).
# GENUS_PACKAGES must name a built .lake/packages of mathlib v4.36.0, as for recheck.sh.
# The first call compiles the untouched modules once into .mutbuild; later calls reuse them.
set -eu
cd "$(dirname "$0")/.."
: "${GENUS_PACKAGES:?set GENUS_PACKAGES to the absolute path of a built .lake/packages}"
build="$PWD/.mutbuild"
LEAN_PATH="$build"
for d in "$GENUS_PACKAGES"/*/.lake/build/lib/lean
do
    if test -d "$d"; then LEAN_PATH="$LEAN_PATH:$d"; fi
done
export LEAN_PATH
if ! test -f "$build/Genus.olean"; then
    mkdir -p "$build"
    for module in Rank Four Walk Rotation Incidence Flow Boundary Euler Parity Handles Optimal Surface Splice Tile Bundles Tensor Sharpness Block Genus
    do
        git diff --quiet -- "$module.lean" 2>/dev/null || { echo "error: $module.lean is modified; build .mutbuild from untouched sources" >&2; exit 1; }
        lean -t0 -j2 -o "$build/$module.olean" "$module.lean" >/dev/null
    done
fi
lean -t0 -j2 -DwarningAsError=true "$1"
