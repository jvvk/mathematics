set -eu
export PYTHONPATH=round3:.
python3 -B high.py
python3 -B local.py
python3 -B cert.py EBCA
python3 -B switch.py
python3 -B runover.py
echo "All assertions passed"
python3 -B dswitch.py
python3 -B drun.py
echo "Direct assertions passed"
python3 -B nrun.py
echo "Middle assertions passed"
python3 -B irun.py
python3 -B bcheck.py
python3 -B ucheck.py
echo "All range and switch checks passed"
python3 -B meeting.py
python3 -B events.py
python3 -B central.py
python3 -B series4.py
echo "Central series checks passed"
