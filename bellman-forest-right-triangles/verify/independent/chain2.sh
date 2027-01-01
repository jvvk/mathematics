#!/bin/zsh
# Claude: run after rerun_ball.sh exits: thin lower sweep, then caps upper (one heavy process at a time, nice 19).
cd ${0:A:h}
while pgrep -f rerun_ball.sh > /dev/null; do sleep 20; done
echo "thin sweep start $(date +%H:%M)"
nice -n 19 timeout 14400 python3 -u thin_lower_sweep.py > rerun_logs/thin_lower_sweep.log 2>&1
echo "thin sweep end rc=$? $(date +%H:%M): $(tail -1 rerun_logs/thin_lower_sweep.log)"
rm -f rerun_logs/rt3_caps_upper.done
echo "caps upper start $(date +%H:%M)"
nice -n 19 timeout 14400 python3 -u rt3_caps_upper.py > rerun_logs/rt3_caps_upper.log 2>&1 && touch rerun_logs/rt3_caps_upper.done
echo "caps upper end rc=$? $(date +%H:%M): $(tail -1 rerun_logs/rt3_caps_upper.log)"
