#!/bin/sh
set -eu
export TMPDIR="$PWD"
export PYTHONDONTWRITEBYTECODE=1
python3 -B verify_d.py
sh build.sh
python3 -B local.py
