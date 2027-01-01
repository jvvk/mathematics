#!/bin/zsh
# Claude: every certification of the independent check, one line each (name, result file, command).
#   zsh run_all.sh all            run everything (about 13 hours on one core; the insert sweep, RT4 high and the direct escape identities dominate)
#   zsh run_all.sh final          only the FINAL set below (results whose code changed after they were written)
#   zsh run_all.sh <name> ...     the named items
#   zsh run_all.sh status         done / total and the last line of each finished item
#   zsh run_all.sh report         final_logs/FINAL_STATUS.tsv: each item's last run (STATUS.tsv) and a fresh validation
# One process at a time, nice 15, each capped. Resumable: an item with final_logs/<name>.done is skipped. Before an
# item first runs, its old result file is moved to prefinal/ so the script's own checkpoint cannot reuse old boxes;
# a killed item resumes from its own checkpoint. An item is marked done only if it exits 0 AND validate.py passes
# its result file; failed items are listed in final_logs/FAILED and the run exits 1.
cd ${0:A:h}
mkdir -p final_logs prefinal
L=final_logs

typeset -a ORDER
typeset -A JS CMD CAP CACHE
typeset -i NFAIL=0
# Each argument is kept as one word (quoted with (q-)); a literal '&&' argument chains two commands.
add() {
  local n=$1 a s=; ORDER+=$1; JS[$1]=$2; CAP[$1]=$3; shift 3
  for a in "$@"; do if [[ $a == '&&' ]]; then s+=" &&"; else s+=" ${(q-)a}"; fi; done
  CMD[$n]=${s# }
}
unset PYTHONOPTIMIZE              # assertions implement some certifications: never run optimised
export PYTHONDONTWRITEBYTECODE=1
# Version of an item: deps.py hashes its own scripts (closed under local imports) and the input data they read
# (the first certificates' weight tables). final_logs/<item>.done holds the hash it passed with, and .started the hash
# it began with. A done item whose hash has changed is stale and runs again; a resumed item whose hash changed
# restarts from scratch (partial results and caches go to prefinal/). No result or checkpoint outlives its inputs.
itemhash() { python3 deps.py hash ${(Q)${(z)CMD[$1]}} }

# RT1, RT2 (rounds 1-2)
add rt1_rigorous      rt1_rigorous.json        3600  python3 -u rt1_rigorous.py 0.0001
add rt2_direct        rt2_direct_aux.json      3600  python3 -u rt2_direct.py
add rt2_sharp_rig     rt2_sharp_ord.json       3600  python3 -u rt2_sharp_rig.py
add rt2_lower_aux     rt2_lower_aux.json       3600  python3 -u rt2_lower_aux.py
add rt2_poly          rt2_poly.json            3600  python3 -u rt2_poly.py
add rt2_crossing      -                        3600  python3 -u rt2_crossing.py
add near30_others     -                        3600  python3 -u near30_others.py
add rt2_repair        rt2_repair.json          3600  python3 -u rt2_repair.py
add rt2_adjusted      rt2_adjusted.json        3600  python3 -u rt2_adjusted.py
add rt2_asym_lower    rt2_asym_lower.json      3600  python3 -u rt2_asym_lower.py
add rt2_asym_escape   rt2_asym_escape.json     3600  python3 -u rt2_asym_escape.py
add rt2b_escape       rt2b_escape.json         7200  python3 -u rt2b_escape.py 0.497 0.627 rt2b_escape.json
add rt2b_escape_slope rt2b_escape_slope.json   3600  python3 -u rt2b_escape_slope.py 0.46822 0.49649901103 rt2b_escape_slope.json
add rt2b_lower_slope  rt2b_lower_slope.json    3600  python3 -u rt2b_lower_slope.py
add rt2b_lower        rt2b_lower.json          7200  python3 -u rt2b_lower.py
add rt2b_switch       rt2b_switch.json         3600  python3 -u rt2b_switch.py
add rt2b_controls     -                        3600  python3 -u rt2b_controls.py
# RT3 (round 3)
add rt3_slope_aux     rt3_slope_aux.json       3600  python3 -u rt3_slope_aux.py
add rt3_slope_lower   rt3_slope_lower.json     3600  python3 -u rt3_slope_lower.py 0.51134 0.52026164 rt3_slope_lower.json
add rt3_slope_escape  rt3_slope_escape.json    3600  python3 -u rt3_slope_escape.py 0.51134 0.52026164 rt3_slope_escape.json
add rt3_slope_upper   rt3_slope_upper.json     3600  python3 -u rt3_slope_upper.py
add rt3_orders        rt3_orders.json          3600  python3 -u rt3_orders.py
add rt3_high_lower    rt3_high_lower.json      7200  python3 -u rt3_high_lower.py
add rt3_high_small    rt3_high_small_hand.json                      3600  python3 -u rt3_high_small_hand.py
add rt3_caps_lower    rt3_caps_lower.json      3600  python3 -u rt3_caps_lower.py
add rt3_caps_upper    rt3_caps_upper.json     10800  python3 -u rt3_caps_upper.py
add thin_lower        thin_lower.json          7200  python3 -u thin_lower_sweep.py
add thin_switch       thin_switch.json         3600  python3 -u thin_switch.py
add mid_sweep         mid_sweep.json          10800  python3 -u mid_sweep.py
CACHE[mid_switch_sym]=mid_switch_sym.json   # the sym run rewrites the identities file, then the boxes in mid_switch.json
add mid_switch_sym    mid_switch.json          7200  python3 -u mid_switch.py sym
add mid_switch_ctrl   mid_switch_controls.json 3600  python3 -u mid_switch_ctrl.py
# RT4 high.md
add rt4_high_paths    rt4_high_paths.json      3600  python3 -u rt4_high_paths.py
add rt4_high_late     rt4_high_late.json       7200  python3 -u rt4_high_late.py
add rt4_high_local    rt4_high_local.json     14400  python3 -u rt4_high_local.py '&&' python3 -u rt4_high_local.py deep '&&' python3 -u rt4_high_local.py controls
add rt4_high_C        rt4_high_C.json         10800  python3 -u rt4_high_C.py
add rt4_high_smallf   rt4_high_smallf.json     7200  python3 -u rt4_high_smallf.py
CACHE[rt4_high_early]=rt4_high_early_leaves.json   # geometry-keyed leaf cache: never reused across code changes
add rt4_high_early    rt4_high_early.json     43200  python3 -u rt4_high_early.py EBCA
add rt4_high_early_ctrl rt4_high_early_ctrl.json 14400  python3 -u rt4_high_early_ctrl.py
add rt4_high_assembly rt4_high_assembly.json   3600  python3 -u rt4_high_assembly.py
# RT4 direct.md
add direct_esc_sym    direct_escape_sym.json  36000  python3 -u direct_escape_sym_run.py
add direct_low_sym    direct_lower_sym.json    7200  python3 -u direct_lower_sym_run.py -1
add direct_sweep      direct_sweep.json       10800  python3 -u direct_sweep.py
add direct_window     direct_window.json       7200  python3 -u direct_window.py
add direct_ident      direct_switch_ident.json 28800 python3 -u direct_switch_ident_run.py
add direct_ident_num  direct_ident_num.json    3600  python3 -u direct_ident_num.py
add direct_tight_num  direct_tight_num.json    3600  python3 -u direct_tight_num.py
add direct_early5     direct_early5.json       3600  python3 -u direct_early5.py
# RT4 middle.md
add mid4_esc_sym      mid4_escape_sym.json     7200  python3 -u mid4_escape_sym.py
add mid4_generic_sym  mid4_generic_sym.json    3600  python3 -u mid4_generic_sym.py
add mid4_sweep        mid4_sweep.json         18000  python3 -u mid4_sweep.py
add mid4_switch       mid4_switch.json        10800  python3 -u mid4_switch.py
# prove 10 only: the symbolic proof closes for mode 10; modes 6-9 and 11 are the five middle.md switches graded
# numerics-only (mid4_ident_num below), as the paper says.
add mid4_ident        mid4_ident.json         14400  python3 -u mid4_ident.py prove 10
add mid4_tight_num   mid4_tight_num.json      3600  python3 -u mid4_tight_num.py
add mid4_ident_num    mid4_ident_num.json      3600  python3 -u mid4_ident_num.py
add mid4_ident_ranges mid4_ident_ranges.json   3600  python3 -u mid4_ident_ranges.py
# RT4 insert.md
add ins_esc_sym       ins_escape_sym.json      3600  python3 -u ins_escape_sym.py
add ins_low_sym       ins_lower_sym.json       7200  python3 -u ins_lower_sym.py prove
add ins_sweep         ins_sweep.json          36000  python3 -u ins_sweep.py
add ins_switch        ins_switch.json         10800  python3 -u ins_switch.py
add ins_ident         ins_ident.json           7200  python3 -u ins_ident.py
# RT4 bridge.md
add bridge_esc_sym    bridge_escape_sym.json   3600  python3 -u bridge_escape_sym.py
add bridge_low_sym    bridge_lower_sym.json    3600  python3 -u bridge_lower_sym.py
add bridge_sweep      bridge_sweep.json        7200  python3 -u bridge_sweep.py
add bridge_switch     bridge_switch.json       3600  python3 -u bridge_switch.py 19
add bridge_up_sweep   bridge_upper_sweep.json  3600  python3 -u bridge_upper_sweep.py
add bridge_up_switch  bridge_upper_switch.json 3600  python3 -u bridge_upper_switch.py 21 20
# RT4 overlap.md and central.md
add ov_esc_sym        ov_escape_sym.json       3600  python3 -u ov_escape_sym.py
add ov_low_sym        ov_lower_sym.json        3600  python3 -u ov_lower_sym.py
add ov_sweep          ov_sweep.json           18000  python3 -u ov_sweep.py
add ov_switch         ov_switch.json           7200  python3 -u ov_switch.py
add cent_events       cent_events.json         3600  python3 -u cent_events.py
add cent_check        cent_check.json          3600  python3 -u cent_check.py
add cent_lp_check     cent_lp_check.json      3600  python3 -u cent_lp_check.py
add validate_selftest -                        600  python3 -u validate_selftest.py
# controls across the box tests
add controls_all      controls_all.json        7200  python3 -u controls_all.py

# results whose code changed after they were written (31 Dec audit), plus rt2b_lower (engine2 edited mid-run)
FINAL=(rt2_sharp_rig rt2_poly rt2_repair rt2_adjusted rt2_asym_lower rt2b_lower_slope rt2b_lower rt2b_switch
       rt3_slope_lower rt3_slope_escape rt3_slope_upper rt3_orders rt3_high_lower rt3_caps_lower mid_sweep
       mid_switch_sym mid_switch_ctrl rt4_high_local direct_esc_sym direct_low_sym direct_sweep direct_window
       direct_ident mid4_esc_sym mid4_switch ins_low_sym ins_ident bridge_switch bridge_up_sweep)

run_item() {
  local n=$1
  [[ -n ${CMD[$n]} ]] || { echo "unknown item $n"; return 2 }
  local js=${JS[$n]} h=$(itemhash $n)
  if [[ -f $L/$n.done ]]; then
    [[ $(cat $L/$n.done) == $h ]] && { echo "skip $n"; return 0 }
    echo "stale $n: inputs changed since it passed ($(cat $L/$n.done) -> $h)"; rm -f $L/$n.done $L/$n.started
  fi
  if [[ -f $L/$n.started && $(cat $L/$n.started) != $h ]]; then   # code changed since the first start
    echo "restart $n: code changed ($(cat $L/$n.started) -> $h)"; rm -f $L/$n.started
  fi
  if [[ ! -f $L/$n.started ]]; then   # first start: old results and caches go to prefinal/, never reused
    for f in $js ${CACHE[$n]}; do [[ $f != - && -n $f && -f $f ]] && mv $f prefinal/$f; done
    echo $h > $L/$n.started
  fi
  echo "start $n $(date +%H:%M)"
  nice -n 15 timeout ${CAP[$n]} zsh -c "${CMD[$n]}" > $L/$n.log 2>&1
  local rc=$? vrc=0
  if [[ $rc == 0 && $js != - ]]; then
    if [[ -f $js ]]; then python3 validate.py $js >> $L/$n.log 2>&1; vrc=$?; else echo "missing $js" >> $L/$n.log; vrc=1; fi
  fi
  if [[ $rc == 0 && $vrc == 0 ]]; then echo $h > $L/$n.done; else NFAIL+=1; echo $n >> $L/FAILED; fi
  print -r -- "$n	$rc	$vrc	$(date '+%Y-%m-%d %H:%M')	$h" >> $L/STATUS.tsv
  echo "end $n rc=$rc valid=$vrc $(date +%H:%M): $(tail -1 $L/$n.log | cut -c1-160)"
}

case $1 in
  status)
    local d=0
    for n in $ORDER; do [[ -f $L/$n.done ]] && { d=$((d+1)); echo "done $n: $(tail -1 $L/$n.log | cut -c1-120)" }; done
    echo "$d / ${#ORDER} done"; for n in $FINAL; do [[ -f $L/$n.done ]] || echo "final pending $n"; done ;;
  report)   # consolidated final record: every item's last run and a fresh validation of its result file
    { print -- "item\tlast rc\tlast valid\tlast run\tcode\tdone (hash current)\trevalidated now"
      for n in $ORDER; do
        local last=$(awk -F'\t' -v n=$n '$1==n' $L/STATUS.tsv 2>/dev/null | tail -1 | cut -f2-5)
        local v=-; [[ ${JS[$n]} != - ]] && { python3 validate.py ${JS[$n]} > /dev/null 2>&1 && v=OK || v=FAIL }
        local dn=no; [[ -f $L/$n.done && $(cat $L/$n.done) == $(itemhash $n) ]] && dn=yes
        print -- "$n\t${last:-none\t\t\t}\t$dn\t$v"
      done } > $L/FINAL_STATUS.tsv
    # clean = last recorded run exited 0 and validated, and the result file revalidates now. The done column (hash of
    # the current inputs matches the passing run) is informative only: done markers are local, not shipped.
    local nbad=$(awk -F'\t' 'NR>1 && ($2!=0 || $3!=0 || $7=="FAIL")' $L/FINAL_STATUS.tsv | tee /dev/stderr | wc -l)
    echo "$(( $(grep -c "" $L/FINAL_STATUS.tsv) - 1 )) items, $nbad not clean"; NFAIL=$nbad ;;
  all)   for n in $ORDER; do run_item $n; done; echo "ALL DONE $(date +%H:%M) failed=$NFAIL" ;;
  final) for n in $FINAL; do run_item $n; done; echo "FINAL DONE $(date +%H:%M) failed=$NFAIL" ;;
  *)     for n in "$@"; do run_item $n; done; echo "failed=$NFAIL" ;;
esac
exit $(( NFAIL > 0 ))
