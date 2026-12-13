#!/usr/bin/env bash
# Rerun every check. The six round*.py outputs are compared with the saved .out files;
# poncelet.py and visual.py assert their own checks and regenerate Figure 1 and the header picture.
# Stops at the first failure with a non-zero exit status.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in round1_checks round1_cold_check round2_checks round2_cold_check round2_pentagon_search round2_four_reflective_test; do
  python3 -I "$f.py" > "$tmp/$f.out"
  diff -u "$f.out" "$tmp/$f.out"
  echo "ok  $f"
done
python3 -I poncelet.py > /dev/null
echo "ok  poncelet"
python3 -I visual.py > /dev/null
echo "ok  visual"
echo "all checks reproduced"
