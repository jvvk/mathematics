#!/bin/sh
# Run in the project root with "sh proof/replay.sh main" etc.
# Requires a C++17 compiler, Python 3, a POSIX shell, and timeout.
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
mkdir -p proof/replay
export TMPDIR="$PWD/proof/replay"
export CLANG_MODULE_CACHE_PATH="$TMPDIR/modules"
compile_check() {
    timeout 60 "${CXX:-c++}" -std=c++17 -O3 -UNDEBUG "proof/$1.cpp" -o "proof/replay/$1"
}
run_check() {
    program="$1"
    seconds="$2"
    label="$3"
    shift 3
    timeout "$seconds" "proof/replay/$program" "$@" > "proof/replay/$label.log"
    timeout 5 cmp "proof/$label.log" "proof/replay/$label.log"
    printf 'Verified %s\n' "$label"
}
case "${1:-main}" in
    main)
        timeout 25 python3 proof/small.py > proof/replay/small.log
        timeout 5 cmp proof/small.log proof/replay/small.log
        for test in eight fractional; do
            timeout 35 python3 "proof/$test.py" > "proof/replay/$test.log"
            timeout 5 cmp "proof/$test.log" "proof/replay/$test.log"
        done
        compile_check verify
        run_check verify 1200 verify
        compile_check mass
        run_check mass 600 mass
        ;;
    symmetry)
        compile_check triples
        run_check triples 1000 triples
        compile_check stable
        run_check stable 4200 moved moved
        run_check stable 4200 two two
        compile_check involution
        run_check involution 3600 involution
        ;;
    last)
        compile_check last
        # Three independent single-threaded searches. Each log is flushed
        # every 50 cases. Wait for all jobs even if one fails.
        pids=""
        for part in 0 1 2; do
            timeout 4200 proof/replay/last "$part" 3 0 26712 > "proof/replay/part$part.log" &
            pids="$pids $!"
        done
        failed=0
        for pid in $pids; do
            wait "$pid" || failed=1
        done
        test "$failed" -eq 0
        for part in 0 1 2; do
            # Only the CPU timings are allowed to differ.
            timeout 5 sed 's/ seconds [0-9.]*$//' "proof/replay/part$part.log" > "proof/replay/part$part.actual"
            timeout 5 sed 's/ seconds [0-9.]*$//' "proof/part$part.log" > "proof/replay/part$part.expected"
            timeout 5 cmp "proof/replay/part$part.actual" "proof/replay/part$part.expected"
            printf 'Verified part %s\n' "$part"
        done
        ;;
    *) echo "Usage: sh proof/replay.sh [main|symmetry|last]" >&2; exit 2;;
esac

