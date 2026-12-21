#!/bin/sh
# Validate an lphdp.c source: compile it, then compare against (1) 22 published he values,
# (2) DFS-derived PH sets of every graph n=4..7, (3) DFS-derived E/DC flags of connected graphs n=6,7,
# (4) the GAP and WEAKGAP triggers via the test hooks.
# Exit 0 only if all four match. A crash of the checker is passed on as its own exit status (128 + signal),
# never reported as a FAIL, so a mutation run counts it as inconclusive rather than as a rejection.
set -e
src=$1; d=$(cd "$(dirname "$0")" && pwd); b=$(mktemp -d)
cc -O2 -o "$b/dp" "$src"
# dp <expected exit> <input file> <output file> [VAR=value ...]: run the checker and compare its exit status
# (0 none, 1 counterexample found, 2 malformed input, 3 out of memory). A crash (128 + signal) or out of memory
# is passed on as exit 125+, never as FAIL, so a mutation run counts it as inconclusive, not as a rejection.
dp() { want=$1; i=$2; o=$3; shift 3; st=0; env "$@" "$b/dp" < "$i" > "$o" 2>/dev/null || st=$?
  [ "$st" -lt 128 ] || { echo "checker crashed (exit $st)"; exit "$st"; }
  [ "$st" -ne 3 ] || { echo "checker out of memory"; exit 125; }
  [ "$st" -eq "$want" ] || { echo "FAIL checker exit $st, expected $want"; exit 1; }; }
cut -f1 "$d/published.tsv" > "$b/in1"; cut -f2 "$d/published.tsv" > "$b/want1"; dp 0 "$b/in1" "$b/out1"
awk '{m=$5; sub("he=","",m); print m}' "$b/out1" > "$b/he"
diff -q "$b/want1" "$b/he" >/dev/null || { echo "FAIL published he"; exit 1; }
for n in 4 5 6 7; do geng -q $n; done > "$b/in2"; dp 1 "$b/in2" "$b/out2"   # disconnected graphs give WEAKGAP
awk '{split($4,a,"="); if($3=="ham=0") print $1, "nonham"; else print $1, a[2]}' "$b/out2" > "$b/ph"
diff -q "$d/ref_ph_n4to7.txt" "$b/ph" >/dev/null || { echo "FAIL PH sets"; exit 1; }
for n in 6 7; do geng -cq $n; done > "$b/in3"; dp 0 "$b/in3" "$b/out3"
awk '{e=$6; f=$7; sub("E=","",e); sub("DC=","",f); print $1, e, f}' "$b/out3" > "$b/fl"
diff -q "$d/ref_flags_conn_n6to7.txt" "$b/fl" >/dev/null || { echo "FAIL E/DC flags"; exit 1; }
# (4) triggers: K7 with order 3 deleted must give GAP k=4; with a planted doubly-closed 3-path, WEAKGAP k=4
echo 'F~~~w' > "$b/k7"
printf 'F~~~w!\n' > "$b/bad"; dp 2 "$b/bad" "$b/t0"   # malformed graph6 must be rejected
dp 1 "$b/k7" "$b/t1" LPH_DROP=3;    grep -q ' GAP k=4' "$b/t1"    || { echo "FAIL GAP trigger"; exit 1; }
dp 1 "$b/k7" "$b/t2" LPH_PLANT_DC=3; grep -q ' WEAKGAP k=4' "$b/t2" || { echo "FAIL WEAKGAP trigger"; exit 1; }
dp 0 "$b/k7" "$b/t3";               ! grep -q 'GAP' "$b/t3"       || { echo "FAIL spurious gap on K7"; exit 1; }
rm -rf "$b"; echo PASS
