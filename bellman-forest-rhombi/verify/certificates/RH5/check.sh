#!/bin/sh
set -eu
python3 -B checks.py
python3 -B certify.py
python3 -B obstruction.py
