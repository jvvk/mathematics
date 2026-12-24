#!/bin/sh
# Runs every check of the paper. Passes only if each prints its sentinel and no FAIL line appears.
set -u
cd "$(dirname "$0")"
out=$(mktemp)
gp -q thue.gp > "$out.1" 2>&1
echo 'verify(150)' | gp -fq fast.gp > "$out.2" 2>&1
python3 -I recheck.py > "$out.3" 2>&1
gp -q search.gp > "$out.4" 2>&1
cat "$out.1" "$out.2" "$out.3" "$out.4"
ok=1
grep -q '^PASS' "$out.1" || ok=0
grep -q '^FAST PASS t <= 150' "$out.2" || ok=0
grep -q '^RECHECK PASS' "$out.3" || ok=0
grep -q '^SEARCH PASS' "$out.4" || ok=0
grep -q 'FAIL' "$out.1" "$out.2" "$out.3" "$out.4" && ok=0
rm -f "$out" "$out.1" "$out.2" "$out.3" "$out.4"
if [ "$ok" = 1 ]; then echo "ALL CHECKS PASS"; exit 0; else echo "CHECK FAILED"; exit 1; fi
