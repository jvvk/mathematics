#!/bin/sh
# Rerun every proof checker and compare with the stored outputs, then the independent checkers.
# Python 3.9+, standard library only. Stops at the first failure. About one minute.
set -e
cd "$(dirname "$0")"
for d in r1 r2 r3 r4 r5; do
  (cd "$d" && python3 -B verify.py > /tmp/verify_$$.out && cmp -s /tmp/verify_$$.out verify.out) \
    || { echo "FAIL: $d/verify.py"; exit 1; }
  echo "ok: $d/verify.py matches verify.out"
done
rm -f /tmp/verify_$$.out
(cd r3 && python3 -B -c "import small; small.verify()" > /dev/null) && echo "ok: r3 small words"
for x in A B C D E; do
  (cd independent/certificates && python3 -B "j4_$x.py" > /dev/null) || { echo "FAIL: j4_$x.py"; exit 1; }
  echo "ok: independent/certificates/j4_$x.py"
done
echo "all checks passed"
