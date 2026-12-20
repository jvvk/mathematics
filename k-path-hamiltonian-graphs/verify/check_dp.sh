#!/bin/sh
# Validate an lphdp.c source: compile it, then compare against (1) 22 published he values,
# (2) DFS-derived PH sets of every graph n=4..7, (3) DFS-derived E/DC flags of connected graphs n=6,7,
# (4) the GAP and WEAKGAP triggers via the test hooks.
# Exit 0 only if all three match.
set -e
src=$1; d=$(cd "$(dirname "$0")" && pwd); b=$(mktemp -d)
cc -O2 -o "$b/dp" "$src"
cut -f1 "$d/published.tsv" | "$b/dp" 2>/dev/null | awk '{m=$5; sub("he=","",m); print m}' > "$b/he"
cut -f2 "$d/published.tsv" | diff -q - "$b/he" >/dev/null || { echo "FAIL published he"; exit 1; }
for n in 4 5 6 7; do geng -q $n; done | "$b/dp" 2>/dev/null | awk '{split($4,a,"="); if($3=="ham=0") print $1, "nonham"; else print $1, a[2]}' > "$b/ph"
diff -q "$d/ref_ph_n4to7.txt" "$b/ph" >/dev/null || { echo "FAIL PH sets"; exit 1; }
for n in 6 7; do geng -cq $n; done | "$b/dp" 2>/dev/null | awk '{e=$6; f=$7; sub("E=","",e); sub("DC=","",f); print $1, e, f}' > "$b/fl"
diff -q "$d/ref_flags_conn_n6to7.txt" "$b/fl" >/dev/null || { echo "FAIL E/DC flags"; exit 1; }
# (4) triggers: K7 with order 3 deleted must give GAP k=4; with a planted doubly-closed 3-path, WEAKGAP k=4
echo 'F~~~w' | LPH_DROP=3 "$b/dp" 2>/dev/null | grep -q ' GAP k=4' || { echo "FAIL GAP trigger"; exit 1; }
echo 'F~~~w' | LPH_PLANT_DC=3 "$b/dp" 2>/dev/null | grep -q ' WEAKGAP k=4' || { echo "FAIL WEAKGAP trigger"; exit 1; }
echo 'F~~~w' | "$b/dp" 2>/dev/null | grep -q 'GAP' && { echo "FAIL spurious gap on K7"; exit 1; }
rm -rf "$b"; echo PASS
