#!/bin/zsh
# Claude, 31 Dec: re-run every certification whose boxes came from the old arb(str) constructor (now boxes.ball).
# One process at a time, nice 19. Resumable: an item with rerun_logs/<name>.done is skipped; the stale progress file
# is moved aside once (stale_prebal/), after which the script's own checkpoint file resumes a killed run.
cd ${0:A:h}
item() {  # name json command...
  local name=$1 js=$2; shift 2
  [[ -f rerun_logs/$name.done ]] && { echo "skip $name"; return }
  if [[ -n $js && -f $js && ! -f stale_prebal/$js ]]; then mv $js stale_prebal/$js; fi
  echo "start $name $(date +%H:%M)"
  nice -n 19 timeout 10800 "$@" > rerun_logs/$name.log 2>&1 && touch rerun_logs/$name.done
  echo "end $name rc=$? $(date +%H:%M): $(tail -1 rerun_logs/$name.log)"
}
item rt2_direct     rt2_direct_aux.json  python3 -u rt2_direct.py
item rt2_sharp_rig  rt2_sharp_ord.json   python3 -u rt2_sharp_rig.py
item rt2_lower_aux  rt2_lower_aux.json   python3 -u rt2_lower_aux.py
item rt2_poly       rt2_poly.json        python3 -u rt2_poly.py
item rt2_repair     rt2_repair.json      python3 -u rt2_repair.py
item rt2_adjusted   rt2_adjusted.json    python3 -u rt2_adjusted.py
item rt3_slope_aux  rt3_slope_aux.json   python3 -u rt3_slope_aux.py
item rt3_orders     rt3_orders.json      python3 -u rt3_orders.py
item rt1_rigorous   rt1_rigorous.json    python3 -u rt1_rigorous.py 0.0001
item rt2b_lower_slope rt2b_lower_slope.json python3 -u rt2b_lower_slope.py
item rt2b_lower     rt2b_lower.json      python3 -u rt2b_lower.py
item rt3_caps_upper rt3_caps_upper.json  python3 -u rt3_caps_upper.py
echo "QUEUE DONE $(date +%H:%M)"
