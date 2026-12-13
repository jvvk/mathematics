#!/bin/sh
# Run from this directory. Each command writes its own log.
set -eu
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$PWD${PYTHONPATH:+:$PYTHONPATH}"
python3 -B -u prior/low.py obstruction.py > obstruction.out
python3 -B -u prior/low.py digits.py > digits.out
for n in 3 4 5 6 7; do
    python3 -B -u prior/low.py classify.py "$n" > "degree$n.out"
done
python3 -B -u prior/low.py audit.py 3 4 5 6 7 > controls.out
python3 -B -u prior/low.py classify.py 8 > degree8.out
python3 -B -u prior/low.py audit.py 8 > audit.out
python3 -B -u prior/low.py bounds.py > bounds.out
python3 -B -u prior/low.py high.py > high.out
python3 -B -u prior/low.py cubic.py > cubic.out
python3 -B -u prior/low.py backend.py > backend.out
python3 -B -u prior/low.py second.py 8 0 876 > second.out
python3 -B -u prior/low.py check_prime.py 2 3 5 7 419 421 431 433 439 443 449 457 461 463 467 479 487 491 499 > sample.out
python3 -B -u prior/low.py verify.py > verify.out
