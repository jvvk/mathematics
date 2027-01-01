#!/bin/sh
# Run every mutation suite from this folder. Each planted error must make its checker fail.
set -e
cd "$(dirname "$0")"
for s in r1 r2 r3 r3small r4 r5; do python3 -I mutate.py "$s.toml"; done
