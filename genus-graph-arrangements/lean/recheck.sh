#!/bin/sh
# Use an already built checkout of the pinned mathlib release.
set -eu
cd "$(dirname "$0")"
packages=${1:-"$PWD/.lake/packages"}
test -f "$packages/mathlib/.lake/build/lib/lean/Mathlib/LinearAlgebra/BilinearForm/Orthogonal.olean" || {
    echo "Build mathlib first, or pass the absolute path of a built .lake/packages directory." >&2
    exit 1
}
build="$(mktemp -d)"
LEAN_PATH="$build"
for d in "$packages"/*/.lake/build/lib/lean
do
    if test -d "$d"; then LEAN_PATH="$LEAN_PATH:$d"; fi
done
export LEAN_PATH
lean --version
for module in Rank Four Walk Rotation Incidence Flow Boundary Euler Parity Handles Optimal Surface Splice Tile Bundles Tensor Sharpness Block Genus
do
    echo "Checking $module"
    lean -t0 -j2 -DwarningAsError=true -o "$build/$module.olean" "$module.lean"
done
echo "Replaying compiled project modules in a separate Lean environment"
lean -t0 -j1 -s65536 -DwarningAsError=true Replay.lean
echo "All checks passed"
