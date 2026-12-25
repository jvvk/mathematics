#!/bin/sh
# Runs every checker in this folder; stops at the first failure.
set -e
cd "$(dirname "$0")"
python3 -I certificate.py
python3 -I recheck.py
gp -q order.gp < /dev/null
gp -q audit.gp < /dev/null
gp -q remark1_rank.gp < /dev/null
echo "ALL CHECKERS PASSED"
