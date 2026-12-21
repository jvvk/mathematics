#!/bin/sh
# Exhaustive check of Theorem 1 (and Corollary 5) with the exact checker lphdp.c on all connected graphs.
#   sh run_exhaustive.sh 9            # orders 3..9 in one go (about a minute)
#   sh run_exhaustive.sh 10 8         # order 10 in 8 resumable units (hours); rerun to resume
#   sh run_exhaustive.sh status 10    # units done, totals so far
# Needs nauty's geng and a C compiler. Each output line of lphdp -q is a counterexample; there are none.
# Exits nonzero if geng or the checker fails, if any counterexample is printed, or if a graph total differs
# from the number of connected graphs (OEIS A001349).
set -e
cd "$(dirname "$0")"
cc -O2 -o lphdp lphdp.c
expected() { case $1 in 3) echo 2;; 4) echo 6;; 5) echo 21;; 6) echo 112;; 7) echo 853;; 8) echo 11117;;
  9) echo 261080;; 10) echo 11716571;; *) echo "no A001349 value stored for n=$1" >&2; exit 1;; esac; }
version=$(cksum < lphdp.c | awk '{print $1}')
isint() { case $1 in ''|*[!0-9]*) return 1;; esac; }
if [ "$1" = status ]; then isint "$2" || { echo "usage: sh run_exhaustive.sh status N"; exit 2; }
else
  isint "$1" && [ "$1" -ge 3 ] && [ "$1" -le 10 ] || { echo "usage: sh run_exhaustive.sh N [MOD], 3 <= N <= 10"; exit 2; }
  [ -z "$2" ] || { isint "$2" && [ "$2" -ge 1 ]; } || { echo "MOD must be a positive integer"; exit 2; }
fi
if [ "$1" = status ]; then
  d=runs/n$2; [ -f "$d/MOD" ] || { echo "no run for n=$2"; exit 1; }
  echo "units done: $(ls $d/*.done 2>/dev/null | wc -l | tr -d ' ')/$(cat $d/MOD)"
  cat $d/u*.log 2>/dev/null | awk '{for(i=1;i<=NF;i++){split($i,a,"=");s[a[1]]+=a[2]}} END{for(k in s) print k, s[k]}'
  exit 0
fi
t=$(mktemp)
if [ -z "$2" ]; then
  for n in $(seq 3 "$1"); do
    geng -cq "$n" > "$t"
    st=0; ./lphdp -q < "$t" > "$t.out" 2> "$t.log" || st=$?
    cat "$t.out"; printf 'n=%s %s\n' "$n" "$(cat "$t.log")"
    [ "$st" -eq 0 ] && [ ! -s "$t.out" ] || { echo "FAIL at n=$n (checker exit $st)"; exit 1; }
    grep -q "^graphs=$(expected "$n") " "$t.log" || { echo "FAIL graph total at n=$n"; exit 1; }
  done
  rm -f "$t" "$t.out" "$t.log"; exit 0
fi
N=$1; MOD=$2; d=runs/n$N; mkdir -p $d
if [ -f $d/MOD ]; then
  [ "$(cat $d/MOD)" = "$MOD" ] || { echo "runs/n$N was split into $(cat $d/MOD) units, not $MOD"; exit 1; }
  [ "$(cat $d/VERSION)" = "$version" ] || { echo "runs/n$N was made by another version of lphdp.c"; exit 1; }
else echo $MOD > $d/MOD; echo $version > $d/VERSION; fi
for u in $(seq 0 $((MOD-1))); do
  [ -f $d/u$u.done ] && continue
  geng -cq $N $u/$MOD > "$t"
  st=0; nice -n 15 ./lphdp -q < "$t" > $d/u$u.txt 2> $d/u$u.log || st=$?
  [ "$st" -eq 0 ] && [ ! -s $d/u$u.txt ] || { echo "FAIL in unit $u (checker exit $st)"; cat $d/u$u.txt; exit 1; }
  touch $d/u$u.done
done
rm -f "$t"
sh "$0" status $N
done_units=$(ls $d/*.done | wc -l | tr -d ' ')
[ "$done_units" = "$MOD" ] || { echo "FAIL: $done_units units marked done, expected $MOD"; exit 1; }
total=$(cat $d/u*.log | awk '{for(i=1;i<=NF;i++){split($i,a,"="); if(a[1]=="graphs") s+=a[2]}} END{print s}')
if [ "$total" != "$(expected $N)" ]; then
  rm -f $d/*.done; echo "FAIL graph total $total at n=$N; all units invalidated, rerun to recompute"; exit 1
fi
echo "all $MOD units done; $total graphs, no counterexample"
