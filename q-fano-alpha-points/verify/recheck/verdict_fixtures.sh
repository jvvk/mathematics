#!/bin/sh
# Mutation check for thm2_verdict.py: the real data must PASS, and each doctored copy must FAIL.
#   F1: case 0 (CP-SAT unknown) has no split record           -> a case not closed
#   F2: case 700 (closed by both) has a split record with an open residual
#   F3: case 700's CP-SAT record says COVER
#   F4: F3 plus a second, clean copy of case 700 under another file name that sorts after it (would mask the COVER)
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
V="${1:-$HERE/thm2_verdict.py}"
T=$(mktemp -d)
trap 'rm -rf "${T:?}"' EXIT
PY="${PYTHON:-python3}"
"$PY" "$V" >/dev/null
for f in F1 F2 F3 F4; do
  mkdir "$T/$f"
  cp "$HERE/thm2_cases.txt" "$T/$f/"
  cp -R "$HERE/progress-thm2" "$HERE/progress-split" "$T/$f/"
done
rm "$T/F1/progress-split/case-0000.json"
"$PY" -c "import json,sys;p=sys.argv[1];r=json.load(open(p));r['open']=[[1]];json.dump(r,open(p,'w'))" "$T/F2/progress-split/case-0700.json"
for f in F3 F4; do
  "$PY" -c "import json,sys;p=sys.argv[1];r=json.load(open(p));r['verdict']='COVER';json.dump(r,open(p,'w'))" "$T/$f/progress-thm2/case-0700.json"
done
cp "$HERE/progress-thm2/case-0700.json" "$T/F4/progress-thm2/case-0700x.json"
# each fixture must be rejected by an assertion (exit 1 with AssertionError); a crash or another error is INCONCLUSIVE
for f in F1 F2 F3 F4; do
  set +e
  THM2_DIR="$T/$f" "$PY" "$V" >/dev/null 2>"$T/$f.err"
  code=$?
  set -e
  if [ "$code" -eq 0 ]; then echo "CHECK FAILED: verdict accepted fixture $f"; exit 1; fi
  if [ "$code" -ne 1 ] || ! grep -q AssertionError "$T/$f.err"; then
    echo "INCONCLUSIVE: fixture $f rejected without an assertion (exit $code)"; cat "$T/$f.err"; exit 1
  fi
done
echo "verdict fixtures PASS (real data passes, F1 F2 F3 F4 rejected)"
