#!/bin/sh
# Reruns every check; stops at the first failure.
set -e
cd "$(dirname "$0")"
python3 -I verify_room22.py
python3 -I mutate.py mutants.toml
python3 -I visual.py
echo "REPRODUCED"
