#!/bin/bash
# Claude's independent enumeration of degree 2..14 survivors (Lemmas 7, 8 and the filter of Section 4).
# Build first:  cc -O2 -o enum enum.c -lm      Needs Python 3 with NumPy, mpmath and python-flint (for filt.py).
# This is a numerical cross-check of Codex's certified enumeration, not a second certificate: enum.c screens the
# Toeplitz conditions with a floating-point Cholesky test, filt.py computes roots at 50 digits with mpmath (no interval
# bounds), and filt2.py is a NumPy front end that drops a polynomial only when a root misses the annulus or the root
# test by more than 1e-4 (real roots: |Im| < 1e-9, candidate q: |Im| < 1e-6) and sends everything closer to filt.py.
# Degrees 2..10 run whole through filt.py. Degrees 11..14 are split into resumable units (d, a1); a unit is done when
# parts/d_a1.done exists. Degree 14 took about two days on four cores. The survivor lists are assembled at the end,
# without the leading q column, and compared by compare_survivors.py.
set -u
cd "$(dirname "$0")"
mkdir -p parts
rm -f parts/ALLDONE
for d in 2 3 4 5 6 7 8 9 10; do
  [ -f surv$d ] && continue
  : > list$d
  for a1 in $(seq -18 18); do ./enum $d $a1 >> list$d || exit 1; done
  python3 filt.py < list$d > surv$d.tmp && mv surv$d.tmp surv$d || exit 1
done
unit() { d=$1; a1=$2; f=parts/${d}_${a1}; [ -f $f.done ] && exit 0
  timeout 7200 nice ./enum $d $a1 > $f.list 2> $f.err && timeout 7200 nice python3 filt2.py < $f.list > $f.surv && touch $f.done; }
export -f unit
for d in 11 12 13 14; do for a1 in $(seq -18 18); do echo "$d $a1"; done; done | xargs -P 4 -n 2 bash -c 'unit "$@"' _ \
  || { echo "a unit failed (xargs exit $?)"; exit 1; }
missing=0
for d in 11 12 13 14; do for a1 in $(seq -18 18); do [ -f parts/${d}_${a1}.done ] || { echo "unit $d $a1 not done"; missing=1; }; done; done
[ $missing -eq 0 ] || exit 1
cat surv{2..10} parts/1[123]_*.surv | cut -d' ' -f2- > polys_le13
cat parts/14_*.surv | cut -d' ' -f2- > polys14
python3 compare_survivors.py || exit 1
echo ALLDONE > parts/ALLDONE
