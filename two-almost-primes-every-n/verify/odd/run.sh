#!/bin/sh
set -eu
unset PYTHONOPTIMIZE 2>/dev/null || true
cd "$(dirname "$0")"
mkdir -p verify cache
export TMPDIR="$PWD" CLANG_MODULE_CACHE_PATH="$PWD/cache" XCRUN_CACHE_DIR="$PWD/cache"
check_output(){
  cmp "$1.out" "verify/$1.out"
  printf '%s matches\n' "$1.out"
}
compile_program(){
  clang++ -std=c++17 -O3 -ftrapv "$1.cpp" -o "verify/$1"
}
for name in small constants extra; do
  python3 -B "$name.py" >"verify/$name.out"
  check_output "$name"
done
compile_program middle
verify/middle 29 400 >verify/middle.out
check_output middle
compile_program tail
verify/tail >verify/tail.out
check_output tail
if [ "${1:-}" = full ]; then
  compile_program finite
  verify/finite 0 8 >verify/finite8.out
  check_output finite8
fi
