#!/bin/sh
# Runs every check. Needs Python 3.10+ with numpy. The GAP check is separate, see README.
set -e
cd "$(dirname "$0")"
echo "== the counterexample"; python3 check64.py
echo "== planted errors"; python3 check64.py mutants
echo "== steps of the lower bound"; python3 short_bound.py
echo "== numbers printed in the paper"; python3 paper_numbers.py
