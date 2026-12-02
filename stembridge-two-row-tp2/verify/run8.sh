#!/bin/zsh
# Resumable n = 8 certificate run. Units = children of the root split; unit u_<shape>_<k> is done when its .done
# marker exists (written only after gen exits 0).
#   ./run8.sh          run unfinished units (3 at a time, nice 15, 4 h cap each), then assemble and verify
#   ./run8.sh status   done/total and the latest progress line per unit
# Exit status: 0 only if every unit finished AND both assembled certificates pass ./verify. Any failure -> 1.
set -u
cd "$(dirname "$0")" || exit 1
UNITS=(62:0:0 62:0:1 53:1:0 53:1:1 53:1:2 53:1:3)   # shape:heuristic:k
if [[ "${1:-}" == status ]]; then
  d=0
  for u in $UNITS; do
    IFS=: read s h k <<< "$u"; f=u_${s}_$k
    if [[ -f $f.done ]]; then ((d++)); echo "$f DONE $(tail -1 $f.log)"
    elif [[ -f $f.log ]]; then echo "$f running or failed: $(tail -1 $f.log)"
    else echo "$f pending"; fi
  done
  echo "$d/${#UNITS} units done"; exit 0
fi
runone() {
  IFS=: read s h k <<< "$1"; f=u_${s}_$k
  [[ -f $f.done ]] && return 0
  if HEUR=$h timeout 14400 nice -n 15 ./gen ${s:0:1} ${s:1:1} unit $k $f.txt 2> $f.log; then touch $f.done; return 0; fi
  echo "UNIT FAILED: $f (see $f.log)" >&2; return 1
}
for u in $UNITS; do echo $u; done | xargs -P 3 -I{} zsh -c "$(typeset -f runone); runone {}"
units_rc=$?
run_rc=0
[[ $units_rc -ne 0 ]] && { echo "some units failed (xargs rc $units_rc)" >&2; run_rc=1; }
for s in 62 53; do
  h=$([[ $s == 62 ]] && echo 0 || echo 1)
  want=$(for u in $UNITS; do echo $u; done | grep -c "^$s:")
  have=$(ls u_${s}_*.done 2>/dev/null | wc -l | tr -d ' ')
  if [[ $have != $want ]]; then echo "$s: only $have/$want units done" >&2; run_rc=1; continue; fi
  if ! HEUR=$h ./gen ${s:0:1} ${s:1:1} root cert_$s.txt > /dev/null 2> assemble_$s.log; then
    echo "$s: root step failed" >&2; run_rc=1; continue; fi
  for k in $(seq 0 $((want-1))); do cat u_${s}_$k.txt >> cert_$s.txt || { run_rc=1; continue 2; }; done
  echo "assembled cert_$s.txt"
  if ! ./verify ${s:0:1} ${s:1:1} cert_$s.txt; then echo "$s: VERIFY FAILED" >&2; run_rc=1; fi
done
exit $run_rc
