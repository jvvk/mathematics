#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B check.py
python3 -B mutations.py
python3 -B independent.py
python3 -B recheck_example.py
