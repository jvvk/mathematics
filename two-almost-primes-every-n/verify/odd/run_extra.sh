#!/bin/sh
set -eu
unset PYTHONOPTIMIZE 2>/dev/null || true
cd "$(dirname "$0")"
mkdir -p verify cache
export TMPDIR="$PWD" CLANG_MODULE_CACHE_PATH="$PWD/cache" XCRUN_CACHE_DIR="$PWD/cache"
for name in crosscheck first special; do
  python3 -B "$name.py" >"verify/$name.out"
  cmp "$name.out" "verify/$name.out"
  printf '%s matches\n' "$name.out"
done
if [ "${1:-}" = full ]; then
  clang++ -std=c++17 -O3 -ftrapv uniform.cpp -o verify/uniform
  verify/uniform 0 8 >verify/uniform.out
  cmp uniform.out verify/uniform.out
  printf 'uniform.out matches\n'
fi
python3 -B checklog.py >verify/checklog.out
cmp checklog.out verify/checklog.out
printf 'checklog.out matches\n'
