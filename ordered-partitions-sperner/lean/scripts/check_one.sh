#!/bin/sh
# Compile one Lean file of this project against Mathlib (used by the mutation suite). Run verify.sh first.
set -eu
cd "$(dirname "$0")/.."
if [ -z "${MATHLIB_CACHE_PATH:-}" ]; then
    MATHLIB_CACHE_PATH=$(lake env printenv LEAN_PATH)
fi
LEAN_PATH="$PWD:$MATHLIB_CACHE_PATH" lean "$1"
