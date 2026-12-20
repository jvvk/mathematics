#!/bin/sh
# Compile one Lean file of this project (used by the mutation suite).
# MATHLIB_CACHE_PATH: as in verify.sh (default: lake env printenv LEAN_PATH).
# CORNER_BUILD: a directory holding the .olean files of the untouched modules (for example from a
# verify.sh run); if unset, the first call compiles them once into .mutbuild.
set -eu
cd "$(dirname "$0")/.."
if [ -z "${MATHLIB_CACHE_PATH:-}" ]; then
    MATHLIB_CACHE_PATH="$(lake env printenv LEAN_PATH)"
fi
build="${CORNER_BUILD:-$PWD/.mutbuild}"
export LEAN_PATH="$build:$MATHLIB_CACHE_PATH"
if ! test -f "$build/Explicit.olean"; then
    mkdir -p "$build"
    for mod in $(sed -n '/for mod in/,/^do$/p' verify.sh | sed 's/for mod in//; s/\\//g; s/^do$//'); do
        git diff --quiet -- "$mod.lean" 2>/dev/null || { echo "error: $mod.lean is modified; build from untouched sources" >&2; exit 1; }
        lean -o "$build/$mod.olean" "$mod.lean" >/dev/null
    done
fi
lean "$1"
