#!/bin/sh
# Mutation check for thm2_verdict.py: the real data must PASS, and each doctored copy must FAIL.
#   F1: case 0 (CP-SAT unknown) has no split record           -> a case not closed
#   F2: case 700 (closed by both) has a split record with an open residual
#   F3: case 700's CP-SAT record says COVER
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
V="${1:-$HERE/thm2_verdict.py}"
T=$(mktemp -d)
trap 'rm -rf "${T:?}"' EXIT
"${PYTHON:-python3}" "$V" >/dev/null
for f in F1 F2 F3; do
  mkdir "$T/$f"
  cp "$HERE/thm2_cases.txt" "$T/$f/"
  cp -R "$HERE/progress-thm2" "$HERE/progress-split" "$T/$f/"
done
rm "$T/F1/progress-split/case-0000.json"
python3 -c "import json,sys;p=sys.argv[1];r=json.load(open(p));r['open']=[[1]];json.dump(r,open(p,'w'))" "$T/F2/progress-split/case-0700.json"
python3 -c "import json,sys;p=sys.argv[1];r=json.load(open(p));r['verdict']='COVER';json.dump(r,open(p,'w'))" "$T/F3/progress-thm2/case-0700.json"
# each fixture must be rejected by an assertion (exit 1 with AssertionError), not by a crash or another error
for f in F1 F2 F3; do
  set +e
  THM2_DIR="$T/$f" "${PYTHON:-python3}" "$V" >/dev/null 2>"$T/$f.err"
  code=$?
  set -e
  if [ "$code" -eq 0 ]; then echo "CHECK FAILED: verdict accepted fixture $f"; exit 1; fi
  if [ "$code" -ne 1 ] || ! grep -q AssertionError "$T/$f.err"; then
    echo "CHECK FAILED: fixture $f rejected without an assertion (exit $code)"; cat "$T/$f.err"; exit 1
  fi
done
echo "verdict fixtures PASS (real data passes, F1 F2 F3 rejected)"
