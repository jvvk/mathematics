#!/bin/sh
# Exhaustive check of Theorem 1 (and Corollary 5) with the exact checker lphdp.c on all connected graphs.
#   sh run_exhaustive.sh 9            # orders 3..9 in one go (about a minute)
#   sh run_exhaustive.sh 10 8         # order 10 in 8 resumable units (hours); rerun to resume
#   sh run_exhaustive.sh status 10    # units done, totals so far
# Needs nauty's geng and a C compiler. Each output line of lphdp -q is a counterexample; there are none.
set -e
cd "$(dirname "$0")"
cc -O2 -o lphdp lphdp.c
if [ "$1" = status ]; then
  d=runs/n$2; echo "units done: $(ls $d/*.done 2>/dev/null | wc -l)/$(cat $d/MOD)"
  cat $d/u*.log 2>/dev/null | awk '{for(i=1;i<=NF;i++){split($i,a,"=");s[a[1]]+=a[2]}} END{for(k in s) print k, s[k]}'
  exit 0
fi
if [ -z "$2" ]; then
  for n in $(seq 3 "$1"); do printf 'n=%s ' "$n"; geng -cq "$n" | ./lphdp -q 2>&1 >/dev/null; done
  exit 0
fi
N=$1; MOD=$2; d=runs/n$N; mkdir -p $d; echo $MOD > $d/MOD
for u in $(seq 0 $((MOD-1))); do
  [ -f $d/u$u.done ] && continue
  geng -cq $N $u/$MOD | nice -n 15 ./lphdp -q > $d/u$u.txt 2> $d/u$u.log && touch $d/u$u.done
done
sh "$0" status $N
