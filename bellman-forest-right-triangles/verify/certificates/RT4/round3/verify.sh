#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for file in check bridge orders values series run3 fill edge slope verifyband extend cap3 near
do
  echo "=== $file ==="
  python3 -B "$file.py"
done
echo '=== near --cap ==='
python3 -B near.py --cap
echo '=== numerical cross-checks ==='
python3 -B audit.py
echo 'All checks passed'
