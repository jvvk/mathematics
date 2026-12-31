#!/bin/bash
# Claude's independent enumeration of degree 2..14 survivors (Lemmas 7, 8 and the filter of Section 4).
# Build first:  cc -O2 -o enum enum.c -lm      Needs Python 3 with NumPy, mpmath and python-flint (for filt.py).
# Degrees 2..10 run whole through filt.py (rigorous: 50-digit roots). Degrees 11..14 are split into resumable units
# (d, a1); a unit is done when parts/d_a1.done exists. They go through filt2.py, a NumPy front end that drops a
# polynomial only when a root misses the annulus or the root test by more than 1e-4 and sends everything closer to
# filt.py. The 1e-4 margin is a floating-point argument, not an interval certificate (see filt2.py's header).
# Degree 14 took about two days on four cores. Then: cat surv2..surv10 parts/1[123]_*.surv > polys_le13 (degree <= 13),
# parts/14_*.surv > polys14, and run compare_survivors.py.
set -u
cd "$(dirname "$0")"
mkdir -p parts
for d in 2 3 4 5 6 7 8 9 10; do
  [ -f surv$d ] && continue
  : > list$d
  for a1 in $(seq -18 18); do ./enum $d $a1 >> list$d || exit 1; done
  python3 filt.py < list$d > surv$d.tmp && mv surv$d.tmp surv$d || exit 1
done
unit() { d=$1; a1=$2; f=parts/${d}_${a1}; [ -f $f.done ] && exit 0
  timeout 7200 nice ./enum $d $a1 > $f.list 2> $f.err && timeout 7200 nice python3 filt2.py < $f.list > $f.surv && touch $f.done; }
export -f unit
for d in 11 12 13 14; do for a1 in $(seq -18 18); do echo "$d $a1"; done; done | xargs -P 4 -n 2 bash -c 'unit "$@"' _
missing=0
for d in 11 12 13 14; do for a1 in $(seq -18 18); do [ -f parts/${d}_${a1}.done ] || { echo "unit $d $a1 not done"; missing=1; }; done; done
[ $missing -eq 0 ] || exit 1
echo ALLDONE > parts/ALLDONE
